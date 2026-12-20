import Accuracy.Allocation.Physical.Tracks

/-! # Weights of the classical erasure patterns in a tilted experiment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score

variable {I : Type} [Fintype I] {T : Register} {H : History}
  (C : Layout I T) (Q : SlotsMap I T H) (M : ℕ) (p w : ℝ)

def coefficient (M m : ℕ) (p w : ℝ) : ℂ :=
  (shrink p w:ℂ)^(M-m) * (Real.sqrt w:ℂ)^m

def weight (M m : ℕ) (p w : ℝ) : ℝ :=
  ((shrink p w)^2)^(M-m)*w^m

def changeScale (M : ℕ) (p w : ℝ) (Q : SlotsMap I T H) :=
  scaleMap M (shrink p w) (Real.sqrt w) Q

omit [Fintype I] in
theorem changeScale_two : changeScale M p 2 Q = rescaled M p Q := rfl

theorem coefficient_sq (m : ℕ) (hw : 0 ≤ w) :
    ‖coefficient M m p w‖^2 = weight M m p w := by
  rw [coefficient,weight,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ shrink p w from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,← pow_mul,← pow_mul]
  simp only [mul_comm m 2,mul_comm (M-m) 2,pow_mul,Real.sq_sqrt hw]

theorem mass_coefficient {A B : Type} [Fintype A] [Fintype B] (m : ℕ)
    (hw : 0 ≤ w) (X : Matrix A B ℂ) :
    mass (coefficient M m p w • X) = weight M m p w * mass X := by
  simp only [mass_abs,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    coefficient_sq M p w m hw,Finset.mul_sum]

omit [Fintype I] in
theorem raw_scale (j : H.J) (u : H.P I j) (K : CMatrix T) (b : Color) (x : T)
    (z : T.controlled) :
    raw (changeScale M p w Q) j K b x u z =
      coefficient M (H.m j) p w * raw Q j K b x u z := rfl

theorem inserted_scale (b e : Color) (j : H.J) :
    inserted C (changeScale M p w Q) b e j =
      coefficient M (H.m j) p w • inserted C Q b e j := by
  ext ⟨i,u⟩ z
  simp only [inserted,Matrix.of_apply,raw_scale,Matrix.smul_apply,smul_eq_mul]
  ring

theorem opened_scale (e : Color) (j : H.J) :
    opened C (changeScale M p w Q) e j =
      coefficient M (H.m j) p w • opened C Q e j := by
  ext ⟨i,u⟩ z
  simp only [opened,Matrix.of_apply,raw_scale,Matrix.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] in
theorem replacement_scale (b : Color) (j : H.J) :
    replacement C (changeScale M p w Q) b j =
      coefficient M (H.m j) p w • replacement C Q b j := rfl

theorem data_scale (e : Color) (j : H.J) :
    a C (changeScale M p w Q) e j = coefficient M (H.m j) p w • a C Q e j := by
  rw [a,inserted_scale]
  ext u _
  simp only [a,data,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

end QuantumSwitch.Accuracy.Allocation.Physical
