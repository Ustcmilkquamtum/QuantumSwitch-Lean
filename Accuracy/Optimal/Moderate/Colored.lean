import Accuracy.Optimal.Moderate.SecondMark
import Accuracy.Optimal.Moderate.TintBound

/-! # Cost of applying a directional filter to a marked history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Flow

variable {F G H : Flow M C} {i j : Site n} {p q : Pair k}

open Gaussian
variable {e : M.Event} {R : ℕ} {a c : ℝ}

def paintOp (C : Protocol k n) (A : Type) (I : Finset (Fin n)) (w : Fin k → ℂ) :
    Module.End ℂ (Batch C A) :=
  (wire C A).symm.toLinearMap.comp
    (((ports (entire n)).act (masked I (tint w))).comp (wire C A).toLinearMap)

def color (E : Ensemble M C) (e : M.Event) (w : Fin k → ℂ) : Flow M C →ₗ[ℂ] E.Slice :=
  (E.combine (fun i => paintOp C _ (E.selected e i) w)).comp (see E)

theorem color_part (E : Ensemble M C) (e : M.Event) (w : Fin k → ℂ)
    (F : Flow M C) (i : E.Index) :
    E.part i (color E e w F) = paint (E.selected e i) (tint w) (E.part i (F E)) := rfl

def Cost (E : Ensemble M C) (e : M.Event) (R : ℕ) (F : Flow M C) (a : ℝ) : Prop :=
  ∀ w : Fin k → ℂ, lengthSq w ≤ 1 →
    weight (color E e w F) ≤ Real.exp (6 * (1/4) * R) * a

namespace Cost

theorem mono (h : Cost E e R F a) (hc : a ≤ c) : Cost E e R F c :=
  fun w hw => (h w hw).trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

theorem sum {T : Type} (J : Finset T) {U : T → Flow M C} {A : T → ℝ}
    (h : ∀ j ∈ J, Cost E e R (U j) (A j)) :
    Cost E e R (∑ j ∈ J, U j) (J.card * ∑ j ∈ J, A j) := by
  intro w hw
  rw [map_sum]
  refine (weight_sum_le _ _).trans ?_
  conv => rhs; rw [mul_left_comm]; arg 2; rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => h i hi w hw) (by positivity)

theorem finite {T : Type} (J : Finset T) {U : T → Flow M C} (ha : 0 ≤ a)
    (h : ∀ j ∈ J, Cost E e R (U j) a) {c : ℝ} (hj : J.card ≤ c) :
    Cost E e R (∑ j ∈ J, U j) (c^2 * a) := by
  refine (sum J (A := fun _ => a) h).mono ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj _) ha

theorem sub (hF : Cost E e R F a) (hG : Cost E e R G c) :
    Cost E e R (F-G) (2 * (a+c)) := by
  intro w hw
  rw [map_sub,sub_eq_add_neg]
  refine (weight_add_le _ _).trans ?_
  have hm (z : E.Slice) : weight (-z) = weight z := by simp [weight]
  rw [hm]
  conv => rhs; rw [mul_left_comm]; arg 2; rw [mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (hF w hw) (hG w hw)) (by norm_num)

theorem smul (h : Cost E e R F a) {z : ℂ} (hz : ‖z‖ ≤ 1) : Cost E e R (z • F) a := by
  intro w hw
  rw [map_smul,weight_scale]
  exact (mul_le_of_le_one_left (weight_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (h w hw)

theorem gate (h : Cost E e R F a) (f : M.Event) (s : Fin n) : Cost E e R (Flow.gate f s F) a := by
  intro w hw
  refine le_trans ?_ (h w hw)
  rw [E.split_weight,E.split_weight (color E e w F)]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [color,LinearMap.comp_apply,Ensemble.part_combine,see_apply,gate_part]
  split
  · exact le_rfl
  · rw [map_zero,weight_zero]; exact weight_nonneg _

theorem unit (h : Cost E e R F a) (j : Site n) (q : Pair k) :
    Cost E e R (Flow.unit j q F) (2*a) := by
  intro w hw
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h w hw) (by norm_num))
  rw [E.split_weight,E.split_weight (color E e w F),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    paint_unit_le (E.selected e i) hw j q (E.part i (F E))

theorem centered [NeZero k] (h : Cost E e R F a) (j : Site n) (q : Pair k) :
    Cost E e R (Flow.centered j q F) (6*a) := by
  have he : ‖trUnit q‖ ≤ 1 := by
    unfold trUnit
    split
    · rw [norm_inv,Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos k)
    · norm_num
  rw [centered_apply]
  exact ((h.unit j q).sub (h.smul he)).mono (by linarith)

theorem mark [NeZero k] (h : Cost E e R F a) (f : M.Event) (s : Fin n) (l q : Pair k) :
    Cost E e R (Flow.mark f s l q F) (12*a) := by
  rw [mark_apply]
  exact (((h.gate f s).unit _ _).centered _ _).mono (by linarith)

end Cost

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
