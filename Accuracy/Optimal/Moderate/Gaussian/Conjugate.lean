import Accuracy.Optimal.Moderate.Gaussian.Derivative

/-! # The opposite Wirtinger derivative in normalized coordinates -/

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ} {x : Draw k} {F G : Draw k → ℂ} (i : Axis k)

theorem conj_diff (h : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y => conj (F y)) x :=
  Complex.conjCLE.differentiableAt.comp x h

theorem conj_smooth (h : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun y => conj (F y)) := Complex.conjCLE.contDiff.comp h

@[simp] theorem δbar_const (z : ℂ) (x : Draw k) : δbar (fun _ => z) x i = 0 := by simp [δbar]

theorem δbar_add (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δbar (fun y => F y + G y) x i = δbar F x i + δbar G x i := by
  simp only [δbar,map_add,δ_add i (conj_diff hf) (conj_diff hg)]

theorem δbar_sub (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δbar (fun y => F y - G y) x i = δbar F x i - δbar G x i := by
  simp only [δbar,map_sub,δ_sub i (conj_diff hf) (conj_diff hg)]

theorem δbar_mul (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δbar (fun y => F y * G y) x i = δbar F x i * G x + F x * δbar G x i := by
  simp only [δbar,map_mul,δ_mul i (conj_diff hf) (conj_diff hg),map_add,starRingEnd_self_apply]

theorem δbar_const_mul (z : ℂ) (hf : DifferentiableAt ℝ F x) :
    δbar (fun y => z * F y) x i = z * δbar F x i := by
  rw [δbar_mul i (differentiableAt_const z) hf,δbar_const,zero_mul,zero_add]

theorem δbar_mul_const (z : ℂ) (hf : DifferentiableAt ℝ F x) :
    δbar (fun y => F y * z) x i = δbar F x i * z := by
  rw [δbar_mul i hf (differentiableAt_const z),δbar_const,mul_zero,add_zero]

theorem δbar_sum {J : Type} (s : Finset J) {A : J → Draw k → ℂ}
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    δbar (fun y => ∑ j ∈ s, A j y) x i = ∑ j ∈ s, δbar (A j) x i := by
  simp only [δbar,map_sum,δ_sum i s (fun j hj => conj_diff (ha j hj))]

theorem δbar_prod {J : Type} [DecidableEq J] (s : Finset J) {A : J → Draw k → ℂ}
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    δbar (fun y => ∏ j ∈ s, A j y) x i =
      ∑ j ∈ s, δbar (A j) x i * ∏ t ∈ s.erase j, A t x := by
  simp only [δbar,map_prod,δ_prod i s (fun j hj => conj_diff (ha j hj)),map_sum,
    map_mul,starRingEnd_self_apply]

@[simp] theorem δbar_coord (j : Fin 3) (m : Pair k) (x : Draw k) :
    δbar (fun y => coord y j m) x i = 0 := by simp [δbar]

@[simp] theorem δbar_conj_coord [NeZero k] (j : Fin 3) (m : Pair k) (x : Draw k) :
    δbar (fun y => conj (coord y j m)) x i = if (j,m) = i then 1 else 0 := by
  simp [δbar,apply_ite (starRingEnd ℂ)]

theorem δbar_conj : δbar (fun y => conj (F y)) x i = conj (δ F x i) := by simp [δbar]

theorem δbar_continuous (hf : ContDiff ℝ 1 F) : Continuous (fun x => δbar F x i) :=
  (δ_continuous i (conj_smooth hf)).star

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
