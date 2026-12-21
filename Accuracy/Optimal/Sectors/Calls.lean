import Accuracy.Optimal.Sectors.TestA
import Accuracy.Optimal.Precision.Timeline

/-! # Any adaptive deck with a subnormalized input -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K R : ℕ} [NeZero k] [NeZero K] {E : Register}

/-- The other Haar frame and all remaining parameters are fixed. -/
def scene (F : Frames k K) (b : Bool) (V : Basis k) : Frames k K :=
  if b then {F with VB := V} else {F with VA := V}

variable (J : Recording k K q) (P : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : P.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

/-- The public memory may include arbitrary inaccessible reference registers. -/
def pair (b : Bool) : Chain k q :=
  J.run P (fun V => boxA G O (scene F b V)) (fun V => boxB (scene F b V)) (J.start P d v)

omit [NeZero k] [NeZero K] in
theorem seed_norm : weight (J.start P d v) = weight v := by
  rw [weight_prod_right]
  simp [Recording.start,Matrix.one_apply,weight,mul_ite,apply_ite (‖·‖),ite_pow,
    Finset.sum_ite_irrel]

theorem pair_controlled (hv : weight v ≤ 1) (h : J.HasBudget G d A) (b : Bool) :
    (pair J P d v G O F b).Controlled A := by
  intro u V η hη hη'
  obtain ⟨B⟩ := h u η hη hη'
  refine ⟨{ value := fun t => (1 : CMatrix (P.live t)) ⊗ₖ B.value t
            lower := fun t => Iso.extra_lower (B.lower t)
            start := ?_
            step := ?_
            cross := ?_ }⟩
  · have hs := J.start_value d P v (B.value 0)
    rw [overlap_self] at hs
    refine (congrArg Complex.re hs).le.trans ?_
    rw [Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left B.start (weight_nonneg v)).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le hv)
  · exact fun s => (P.gate s).interaction_le (boxA_iso G O (scene F b V))
      (boxB_iso (scene F b V)) (B.test s) (B.pass s)
  · exact fun s i j hij => (P.gate s).interaction_zero (boxB_iso (scene F b V))
      (silent_A G O (scene F b V) _ hij (B.cross s i j hij)) (B.pass s)

theorem incident_A (ha : 1 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hj : J.valid G) (h : J.HasBudget G d A) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / Real.sqrt (load q k)) (hg : Bound (z^2) (metric G)) :
    Incident (J.split P G O F (J.start P d v)) A z := by
  refine ⟨ha,hT,hz,hz',?_,pair_controlled J P d v G O F hv h false,?_⟩
  · exact (seed_norm J P d v).le.trans hv
  exact J.local_bound P O F (J.start P d v) hj hz hg ha

theorem pair_sectors_A (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hj : J.valid G) (h : J.HasBudget G d A) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / Real.sqrt (load q k)) (hg : Bound (z^2) (metric G))
    (i : Fin (q+1)) :
    SectorBound (small A) (large A) (threshold A) (load q k)
      ((pair J P d v G O F false).fieldAt i) :=
  (incident_A J P d v G O F (by linarith only [ha]) hT hv hj h hz hz' hg).sectors ha i

end QuantumSwitch.Accuracy.Optimal.Sectors
