import Accuracy.Allocation.Terms

/-! # Loss on the data component and uniform moment control of both predictions -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {m : ℕ} {p : ℝ}

theorem predict_zero (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (p : ℝ) (c : Color) (A : Data I m) (B : Rest I m) (G : Flag I m) :
    expect M (predicted C p 0 c A B G) = expect (averaged M) A + expect M B := by
  rw [predicted,ite_eq_left rfl,expect_add (data_rest ..),expect_data,expect_rest]

theorem predict_one (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (hp : p ≤ 1) (c : Color) (A : Data I m) (B : Rest I m) (G : Flag I m) :
    expect M (predicted C p 1 c A B G) =
      (1-p) * expect (averaged M) A + expect M B + expect (liftX M) G := by
  have h₁ : ((Real.sqrt (1-p) : ℂ) • dataTerm C 1 c A + restTerm C 1 B) *
      (flagTerm C c G)ᴴ = 0 := by
    rw [Matrix.add_mul,Matrix.smul_mul,data_flag,rest_flag,smul_zero,add_zero]
  have h₂ : ((Real.sqrt (1-p) : ℂ) • dataTerm C 1 c A) * (restTerm C 1 B)ᴴ = 0 := by
    rw [Matrix.smul_mul,data_rest,smul_zero]
  rw [predicted,ite_eq_right (by decide),expect_add h₁,expect_add h₂,
    expect_smul,Real.sq_sqrt (sub_nonneg.mpr hp),expect_data,expect_rest,expect_flag]

theorem prediction_loss (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (hp : p ≤ 1) (c : Color) (A : Data I m) (B : Rest I m) (G : Flag I m) :
    expect M (predicted C p 1 c A B G) - expect M (predicted C p 0 c A B G) =
      expect (liftX M) G - p * expect (averaged M) A := by
  rw [predict_one M C hp,predict_zero]
  ring

variable [Nonempty I]

omit [DecidableEq I] in
theorem bell_projection (x : I → ℂ) :
    ‖bellScale I * ∑ i, x i‖^2 ≤ ∑ i, ‖x i‖^2 := by
  rw [norm_mul,mul_pow,Test.bell_norm,inv_mul_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa only [Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖))

omit [DecidableEq I] in
theorem mass_data (C : Layout I T) (c : Color) (X : Inserted I T m) :
    mass (data C c X) ≤ mass X := by
  let D : Matrix (Words m (Letter I)) I ℂ :=
    Matrix.of fun w i => X (i,w) (0,C.D c i)
  refine le_trans (b := mass D) ?_ ?_
  · rw [mass_abs,mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Fintype.sum_unique]
    exact bell_projection (D w)
  · refine mass_pick _ _ (fun p => ((p.2,p.1),(0,C.D c p.2))) ?_ (fun _ => rfl)
    rintro ⟨w,i⟩ ⟨v,k⟩
    simp [and_comm]

theorem averaged_one {A : Type} [Fintype A] [DecidableEq A] :
    averaged (1 : CMatrix (I × A)) = 1 := by
  ext p q
  have hI : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [averaged,partialTraceA,Matrix.one_apply,hI]

theorem mass_predicted (C : Layout I T) (h₀ : 0 ≤ p) (hp : p ≤ 1)
    (b : Fin 2) (c : Color) (X Y : Inserted I T m) :
    mass (predicted C p b c (data C c X) (rest C X) (flag C c Y)) ≤
      2 * mass X + mass Y := by
  rw [← expect_one]
  fin_cases b
  · change expect _ (predicted _ _ 0 _ _ _ _) ≤ _
    rw [predict_zero,averaged_one,expect_one,expect_one]
    linarith [mass_data C c X,mass_rest C X,mass_nonneg Y]
  · change expect _ (predicted _ _ 1 _ _ _ _) ≤ _
    rw [predict_one _ _ hp,averaged_one,Cap.lift_one,expect_one,expect_one,expect_one]
    nlinarith [mass_data C c X,mass_rest C X,mass_flag C c Y,mass_nonneg (data C c X)]

end QuantumSwitch.Accuracy.Allocation
