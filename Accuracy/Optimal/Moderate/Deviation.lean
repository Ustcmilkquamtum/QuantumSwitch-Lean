import Accuracy.Optimal.Moderate.PhysicalTrial

/-! # Adding the cutoff errors of finitely many scalar integration rules -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

def Gap (z w : ℂ) (e : ℝ) : Prop := ‖z-w‖ ≤ e

namespace Gap
variable {u v w a b : ℂ} {e f : ℝ}

theorem nonneg (h : Gap u v e) : 0 ≤ e := (norm_nonneg _).trans h

theorem exact_eq (h : u = v) : Gap u v 0 := by simp [Gap,h]

theorem symm (h : Gap u v e) : Gap v u e := by rwa [Gap,norm_sub_rev]

theorem trans (h : Gap u v e) (h' : Gap v w f) : Gap u w (e+f) :=
  (show ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ by simpa only [dist_eq_norm] using dist_triangle u v w).trans
    (add_le_add h h')

theorem mono (h : Gap u v e) (he : e ≤ f) : Gap u v f := le_trans h he

theorem right (h : Gap u v e) (he : v = w) : Gap u w e := he ▸ h

theorem left (h : Gap u v e) (he : u = w) : Gap w v e := he ▸ h

theorem add (h : Gap u v e) (h' : Gap a b f) : Gap (u+a) (v+b) (e+f) := by
  rw [Gap,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem add_left (h : Gap u v e) (a : ℂ) : Gap (a+u) (a+v) e := by
  rwa [Gap,add_sub_add_left_eq_sub]

theorem mul (h : Gap u v e) (a : ℂ) : Gap (a*u) (a*v) (‖a‖*e) := by
  rw [Gap,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem contraction (h : Gap u v e) (ha : ‖a‖ ≤ 1) : Gap (a*u) (a*v) e :=
  (h.mul a).mono (mul_le_of_le_one_left h.nonneg ha)

theorem sum {I : Type} [Fintype I] {F G : I → ℂ} (h : ∀ i, Gap (F i) (G i) e) :
    Gap (∑ i, F i) (∑ i, G i) ((Fintype.card I:ℝ)*e) := by
  rw [Gap,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp

theorem pair {F G : Pair k → ℂ} (h : ∀ i, Gap (F i) (G i) e) :
    Gap (∑ i, F i) (∑ i, G i) ((k:ℝ)^2*e) := by
  simpa [Fintype.card_prod,sq] using sum h

theorem re_lower (h : Gap u v e) : u.re ≤ v.re + e := by
  have hs := (Complex.re_le_norm (u-v)).trans h
  rw [Complex.sub_re] at hs
  linarith

end Gap

variable [NeZero k]
structure Experiment (D : Protocol k n) (X Y : Finset (Fin n)) (p ε α : ℝ) where
  law : Law k
  tests : Tests D p ε X Y
  ha : 0 ≤ α
  small : α*C^2 ≤ 1/2

namespace Experiment

variable (E : Experiment D X Y p ε α)

include E in
theorem size : α ≤ 1 := by
  have hs := E.small
  unfold C at hs
  linarith

def leak (k n j : ℕ) := C * ((2*k:ℝ)*roughStep k n ^ j) * Real.exp (-(k:ℝ))

omit [NeZero k] in
theorem leak_nonneg (k n j : ℕ) : 0 ≤ leak k n j := by
  have hr := zero_le_one.trans (roughStep_one k n)
  unfold leak C
  positivity

omit [NeZero k] in
theorem leak_mono {j l : ℕ} (hl : j ≤ l) : leak k n j ≤ leak k n l := by
  unfold leak C
  gcongr
  exact roughStep_one _ _

def sample (_E : Experiment D X Y p ε α) (m u : Pair k) (P : RecordOp k n) :=
  hit D (averaged D p X Y) Y α m u P

theorem sample_smooth (m u : Pair k) (P : RecordOp k n) :
    ContDiff ℝ 1 (E.sample m u P) := hit_smooth _ _ _ _ _ _ _

theorem sample_bound {P : RecordOp k n} {j : ℕ} (h : Charge D P j)
    (m u : Pair k) (hx : Good x) :
    ‖E.sample m u P x‖ ≤ (2*k:ℝ) * roughStep k n ^ j := by
  obtain ⟨G,H,hG,hH⟩ := hx.physical E.ha E.small
  exact E.tests.coefficient_bound hG hH h m u

end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
