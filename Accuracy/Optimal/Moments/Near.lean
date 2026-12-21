import Accuracy.Optimal.Moments.Tilts
import Accuracy.Optimal.Moments.Tests

/-! # Uniform bounds for tests near the identity -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {k : ℕ} {ℓ : ℝ}

def Cross (B : CMatrix (Data k)) : Prop := ∀ i j : Data k, i.1 = j.1 → B i j = 0

theorem Cross.adj {B : CMatrix (Data k)} (h : Cross B) : Cross Bᴴ := by
  intro i j hij
  simp [Matrix.conjTranspose_apply,h _ _ hij.symm]

theorem Cross.add {B C : CMatrix (Data k)} (h : Cross B) (g : Cross C) : Cross (B+C) := by
  intro i j hij
  simp [h i j hij,g i j hij]

theorem Cross.smul {B : CMatrix (Data k)} (h : Cross B) (t : ℂ) : Cross (t • B) := by
  intro i j hij
  simp [h i j hij]

def Near (ℓ : ℝ) (G : CMatrix (Data k)) : Prop :=
  ∃ B R : CMatrix (Data k), G = 1+(B+R) ∧ Cross B ∧ ‖B‖ ≤ 2/ℓ ∧ ‖R‖ ≤ 1/ℓ^2

theorem Near.close {G : CMatrix (Data k)} (h : Near ℓ G) (hl : 1 ≤ ℓ) :
    ‖G-1‖ ≤ 3/ℓ := by
  obtain ⟨B,R,rfl,_,hb,hr⟩ := h
  have hp : 0 < ℓ := by linarith
  rw [add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add hb hr).trans ?_)
  field_simp
  linarith

set_option maxHeartbeats 600000 in
theorem Near.gram {G : CMatrix (Data k)} (h : Near ℓ G) (hl : 1 ≤ ℓ) :
    ∃ E : CMatrix (Data k), Cross E ∧ Gᴴ * G ≤ 1 + (11/ℓ^2) • (1 : CMatrix (Data k)) + E := by
  have hg := h.close hl
  obtain ⟨B,R,rfl,hb,_,hr⟩ := h
  rw [add_sub_cancel_left] at hg
  refine ⟨B+Bᴴ,hb.add hb.adj,?_⟩
  have hs : (R+Rᴴ).IsHermitian := by simp [Matrix.IsHermitian,add_comm]
  have ho := IsSelfAdjoint.le_algebraMap_norm_self (R+Rᴴ) hs
  rw [Algebra.algebraMap_eq_smul_one] at ho
  have hn : ‖R+Rᴴ‖ ≤ 2/ℓ^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (add_le_add hr hr).trans_eq (by ring)
  have he := shear_gram (B+R) (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  rw [Matrix.conjTranspose_add B R] at he
  have ht : R + Rᴴ ≤ (2/ℓ^2) • (1 : CMatrix (Data k)) :=
    ho.trans (smul_le_smul_of_nonneg_right hn zero_le_one)
  refine he.trans ?_
  rw [show 11/ℓ^2 = (3/ℓ)^2 + 2/ℓ^2 by ring,add_smul]
  calc
    _ = (1 + (3/ℓ)^2 • (1 : CMatrix (Data k)) + (B+Bᴴ)) + (R+Rᴴ) := by abel
    _ ≤ (1 + (3/ℓ)^2 • (1 : CMatrix (Data k)) + (B+Bᴴ)) + (2/ℓ^2) • (1 : CMatrix (Data k)) :=
      add_le_add_right ht _
    _ = _ := by abel

theorem Near.product {B : CMatrix (Data k)} (hb : Cross B)
    (_hl : 0 < ℓ) (h : ‖B‖ ≤ 1/ℓ) : Near ℓ ((1+B) * (1+B)ᴴ) := by
  refine ⟨B+Bᴴ,B*Bᴴ,?_,hb.add hb.adj,?_,?_⟩
  · rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,add_mul,one_mul,mul_add,mul_one]
    abel
  · refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (add_le_add h h).trans_eq (by ring)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,← sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

theorem Near.radial [NeZero k] (u : Axes k) (c : Bit) {r : ℝ} (hl : 0 < ℓ) (hr : |r| ≤ 1/ℓ^2) :
    Near ℓ (u.radial c r) := by
  refine ⟨0,r • u.line c c,by rw [Axes.radial,zero_add],fun _ _ _ => rfl,?_,?_⟩
  · rw [norm_zero]; positivity
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (u.line_norm c c)).trans hr

theorem Near.tilt [NeZero k] (u : Axes k) {c e : Bit} (h : c ≠ e)
    {r : ℝ} (hl : 0 < ℓ) (hr : |r| ≤ 1/ℓ) : Near ℓ (u.tilt c e r) := by
  rw [Axes.tilt,← u.shift_adj c e r,Axes.shift]
  refine Near.product ?_ hl ?_
  · intro i j hij
    rw [Matrix.smul_apply,u.line_off h i j hij,smul_zero]
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (u.line_norm c e)).trans hr

end QuantumSwitch.Accuracy.Optimal.Moments
