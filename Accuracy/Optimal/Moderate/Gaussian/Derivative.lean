import Accuracy.Optimal.Moderate.Gaussian.Basic

/-! # Product, sum and coordinate rules in normalized variables -/

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ} {x : Draw k} {F G : Draw k → ℂ} (i : Axis k)

@[simp] theorem δ_const (z : ℂ) (x : Draw k) : δ (fun _ => z) x i = 0 := by simp [δ]

theorem δ_add (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δ (fun y => F y + G y) x i = δ F x i + δ G x i := by
  rw [δ,wir_add i hf hg,mul_add]
  rfl

theorem δ_sub (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δ (fun y => F y - G y) x i = δ F x i - δ G x i := by
  rw [δ,wir_sub i hf hg,mul_sub]
  rfl

theorem δ_mul (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x) :
    δ (fun y => F y * G y) x i = δ F x i * G x + F x * δ G x i := by
  simp only [δ,wir_mul i hf hg]
  ring

theorem δ_const_mul (z : ℂ) (hf : DifferentiableAt ℝ F x) :
    δ (fun y => z * F y) x i = z * δ F x i := by
  rw [δ_mul i (differentiableAt_const z) hf,δ_const,zero_mul,zero_add]

theorem δ_mul_const (z : ℂ) (hf : DifferentiableAt ℝ F x) :
    δ (fun y => F y * z) x i = δ F x i * z := by
  rw [δ_mul i hf (differentiableAt_const z),δ_const,mul_zero,add_zero]

theorem δ_sum {J : Type} (s : Finset J) {A : J → Draw k → ℂ}
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    δ (fun y => ∑ j ∈ s, A j y) x i = ∑ j ∈ s, δ (A j) x i := by
  simp only [δ,wir_sum i s ha,Finset.mul_sum]

theorem δ_prod {J : Type} [DecidableEq J] (s : Finset J) {A : J → Draw k → ℂ}
    (ha : ∀ j ∈ s, DifferentiableAt ℝ (A j) x) :
    δ (fun y => ∏ j ∈ s, A j y) x i =
      ∑ j ∈ s, δ (A j) x i * ∏ t ∈ s.erase j, A t x := by
  simp only [δ,wir_prod i s ha,Finset.mul_sum,mul_assoc]

@[simp] theorem δ_coord [NeZero k] (j : Fin 3) (m : Pair k) (x : Draw k) :
    δ (fun y => coord y j m) x i = if (j,m) = i then 1 else 0 := by
  unfold coord δ
  rw [wir_const_mul i _ (by fun_prop),wir_apply]
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp [scale,mul_ite,Real.sqrt_pos.mpr hk |>.ne']

@[simp] theorem δ_conj_coord (j : Fin 3) (m : Pair k) (x : Draw k) :
    δ (fun y => conj (coord y j m)) x i = 0 := by
  simp only [coord,map_mul,δ]
  rw [wir_const_mul i _ (by fun_prop),wir_conj_apply,mul_zero,mul_zero]

theorem δ_conj : δ (fun y => conj (F y)) x i = conj (δbar F x i) := by simp [δbar]

theorem δ_continuous (hf : ContDiff ℝ 1 F) : Continuous (fun x => δ F x i) :=
  continuous_const.mul (continuous_wir i hf)

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
