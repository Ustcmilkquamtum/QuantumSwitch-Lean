import Accuracy.Optimal.Moderate.PacketMaps

/-! # Testing the averaged polynomial with a single pair of legal geometries -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

open MeasureTheory
variable [NeZero k]

def place (X : Finset (Fin n)) (G : Geometry k) : Location k n := ⟨G,1,X⟩

def averaged (D : Protocol k n) (p : ℝ) (X Y : Finset (Fin n)) : Packet D :=
  averagePacket D p (place X (Geometry.flat k)) (place Y (Geometry.flat k))

theorem averaged_place (D : Protocol k n) (p : ℝ) (X Y : Finset (Fin n)) (G H : Geometry k) :
    averaged D p X Y = averagePacket D p (place X G) (place Y H) := rfl

theorem sampled_physical (D : Protocol k n) (p : ℝ) (X Y : Finset (Fin n))
    {G H : Geometry k} (hG : G.Z = overA α x) (hH : H.Z = overB α x)
    (z : Basis k × Basis k) :
    samples D (framePacket D p (place X G) (place Y H) z) Y α x =
      readings D p ((place X G).frame z.1) ((place Y H).frame z.2) := by
  rw [samples,← hG,← hH]
  rfl

theorem averaged_signal (D : Protocol k n) (p : ℝ) (hd : Disjoint X Y)
    {G H : Geometry k} (hG : G.Z = overA α x) (hH : H.Z = overB α x) :
    (closeForm X Y [] (samples D (averaged D p X Y) Y α x)).re =
      signalMean D p (place X G) (place Y H) := by
  let L := closeMap D X Y [] α x
  have he (z : Basis k × Basis k) :
      L (framePacket D p (place X G) (place Y H) z) =
        closedValue D p ((place X G).frame z.1) ((place Y H).frame z.2) := by
    rw [show L = closeMap D X Y [] α x by rfl,closeMap_apply,sampled_physical _ _ _ _ hG hH]
    exact close_physical (A := (place X G).frame z.1) (B := (place Y H).frame z.2) D p hd
  have hi : Integrable (fun z => L (framePacket D p (place X G) (place Y H) z)) (frames k) :=
    frames_integrable (L.continuous_of_finiteDimensional.comp
      (framePacket_continuous D p (place X G) (place Y H)))
  rw [← closeMap_apply,averaged_place _ _ _ _ G H]
  rw [average_eval _ _ _ _ L,signalMean]
  refine (integral_re hi).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg Complex.re (he z))

structure Tests (D : Protocol k n) (p ε : ℝ) (X Y : Finset (Fin n)) : Prop where
  hp : 0 ≤ p
  hu : p ≤ 1
  he : ε ≤ p
  disjoint : Disjoint X Y
  all : X ∪ Y = Finset.univ
  correct : ∀ (A B : Location k n), A.slots = X → B.slots = Y → Correct D hp hu A B ε

namespace Tests

variable (t : Tests D p ε X Y) {G H : Geometry k}
include t

theorem each (G H : Geometry k) (z : Basis k × Basis k) :
    Correct D t.hp t.hu ((place X G).frame z.1) ((place Y H).frame z.2) ε :=
  t.correct _ _ rfl rfl

theorem coefficient_bound (hG : G.Z = overA α x) (hH : H.Z = overB α x)
    {j : ℕ} (hP : Charge D P j) (m u : Pair k) :
    ‖hit D (averaged D p X Y) Y α m u P x‖ ≤ (2*k:ℝ) * roughStep k n ^ j := by
  rw [← hitMap_apply,averaged_place _ _ _ _ G H]
  refine average_bound _ _ _ _ _ fun z => ?_
  rw [hitMap_apply,hit,sampled_physical _ _ _ _ hG hH]
  exact hP.pair (t.each G H z) t.he m u

theorem tester_error (hG : G.Z = overA α x) (hH : H.Z = overB α x) (hx : Good x) :
    ‖visible x (samples D (averaged D p X Y) Y α x) - benchmark k p α x‖ ≤ C^2 * (4*ε) := by
  rw [← testMap_apply,averaged_place _ _ _ _ G H]
  refine average_sub_bound _ _ _ _ _ fun z => ?_
  rw [testMap_apply,sampled_physical _ _ _ _ hG hH]
  exact visible_error (t.each G H z) hx hG hH

theorem close_bound (L : Limits R n p) (hG : G.Z = overA α x) (hH : H.Z = overB α x)
    (w : List Bool) :
    ‖closeForm X Y w (samples D (averaged D p X Y) Y α x)‖ ≤ L.depth w.length := by
  rw [← closeMap_apply,averaged_place _ _ _ _ G H]
  refine average_bound _ _ _ _ _ fun z => ?_
  rw [closeMap_apply,sampled_physical _ _ _ _ hG hH]
  exact L.close_depth w (t.each G H z) t.he

theorem open_bound (L : Limits R n p) (hG : G.Z = overA α x) (hH : H.Z = overB α x)
    (hx : Good x) (w : List Bool) :
    ‖openForm X Y w (coord x 0) (samples D (averaged D p X Y) Y α x)‖ ≤
      (k:ℝ)^2 * C^2 * L.depth w.length := by
  rw [← openMap_apply,averaged_place _ _ _ _ G H]
  refine average_bound _ _ _ _ _ fun z => ?_
  rw [openMap_apply,sampled_physical _ _ _ _ hG hH]
  refine (L.open_depth w _ (t.each G H z) t.he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (L.depth_nonneg _)
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.column_bound 0) (by positivity)

theorem average_small (L : Limits R n p) (hG : G.Z = overA α x) (hH : H.Z = overB α x)
    {a : ℝ} (ha : 0 < a) (hb : L.halfPrice ε a ≤ a*p/32) :
    (closeForm X Y [] (samples D (averaged D p X Y) Y α x)).re ≤ p/32 := by
  rw [averaged_signal _ _ t.disjoint hG hH]
  have he := L.signal_upper (A := place X G) (B := place Y H) t.disjoint t.all
    (fun U V => t.each G H (U,V)) t.he ha.le
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,hb]

end Tests

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
