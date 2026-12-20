import Accuracy.TwoSidedCorrection.EdgeEstimates

/-!
# Comparing products before and after contracting a program

The two errors on the outer legs are first order in u. Their product
is second order. This implements the argument after (110) without
moving any two live-system operators past one another.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

structure ProgramComparison (e : Matrix β α ℂ) (u : ℝ)
    (A : Matrix β β ℂ) (a : Matrix α α ℂ) (c : ℝ) : Prop where
  upper : ‖A‖ ≤ c
  lower : ‖a‖ ≤ c
  right : ‖A * e - e * a‖ ≤ c * u
  left : ‖eᴴ * A - a * eᴴ‖ ≤ c * u
  bias : ‖eᴴ * A * e - a‖ ≤ c * u ^ 2

namespace ProgramComparison

variable {e : Matrix β α ℂ} {u c d k : ℝ}
    {A B : Matrix β β ℂ} {a b : Matrix α α ℂ}

theorem weaken (h : ProgramComparison e u A a c) (hu : 0 ≤ u) (hc : c ≤ d) :
    ProgramComparison e u A a d := by
  refine ⟨h.upper.trans hc, h.lower.trans hc, h.right.trans ?_, h.left.trans ?_, h.bias.trans ?_⟩
  all_goals gcongr

theorem exact_pair (he : eᴴ * e = 1) (hu : 0 ≤ u) (hA : ‖A‖ ≤ c) (ha : ‖a‖ ≤ c)
    (hr : A * e = e * a) (hl : eᴴ * A = a * eᴴ) :
    ProgramComparison e u A a c := by
  have hc := (norm_nonneg _).trans hA
  refine ⟨hA, ha, ?_, ?_, ?_⟩
  · rw [hr, sub_self, norm_zero]
    positivity
  · rw [hl, sub_self, norm_zero]
    positivity
  · rw [hl, Matrix.mul_assoc, he, Matrix.mul_one, sub_self, norm_zero]
    positivity

theorem hermitian (he : eᴴ * e = 1) (hu : 0 ≤ u) (hA : ‖A‖ ≤ c) (ha : ‖a‖ ≤ c)
    (h₁ : Aᴴ = A) (h₂ : aᴴ = a) (hr : ‖A * e - e * a‖ ^ 2 ≤ u ^ 2)
    (hb : ‖eᴴ * (A * e - e * a)‖ ≤ u ^ 2) (hc : 1 ≤ c) :
    ProgramComparison e u A a c := by
  have h : ‖A * e - e * a‖ ≤ c * u := by
    refine le_trans ?_ (le_mul_of_one_le_left hu hc)
    nlinarith only [hr, hu, norm_nonneg (A * e - e * a)]
  refine ⟨hA, ha, h, ?_, ?_⟩
  · rw [← l2_opNorm_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, h₁, h₂]
    exact h
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul] at hb
    exact hb.trans (le_mul_of_one_le_left (sq_nonneg _) hc)

theorem one (he : eᴴ * e = 1) (hu : 0 ≤ u) : ProgramComparison e u 1 1 1 :=
  exact_pair he hu (opNorm_one_le _) (opNorm_one_le _) (by simp) (by simp)

theorem neg (h : ProgramComparison e u A a c) : ProgramComparison e u (-A) (-a) c := by
  refine ⟨by simpa using h.upper, by simpa using h.lower, ?_, ?_, ?_⟩
  · simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, norm_sub_rev] using h.right
  · simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, norm_sub_rev] using h.left
  · simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, norm_sub_rev] using h.bias

theorem smul (h : ProgramComparison e u A a c) (z : ℂ) :
    ProgramComparison e u (z • A) (z • a) (‖z‖ * c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h.upper (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h.lower (norm_nonneg _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.right (norm_nonneg _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.left (norm_nonneg _)
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.bias (norm_nonneg _)

theorem add (h : ProgramComparison e u A a c) (g : ProgramComparison e u B b d) :
    ProgramComparison e u (A + B) (a + b) (c + d) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.upper g.upper),
    (norm_add_le _ _).trans (add_le_add h.lower g.lower), ?_, ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.right g.right)
  · rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.left g.left)
  · rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.bias g.bias)

theorem sub (h : ProgramComparison e u A a c) (g : ProgramComparison e u B b d) :
    ProgramComparison e u (A - B) (a - b) (c + d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : ProgramComparison e u A a c) (g : ProgramComparison e u B b d)
    (he : eᴴ * e = 1) (hu : 0 ≤ u) :
    ProgramComparison e u (A * B) (a * b) (3 * c * d) := by
  have hc := (norm_nonneg _).trans h.upper
  have hd := (norm_nonneg _).trans g.upper
  have hd₀ : c * d ≤ 3 * c * d := by nlinarith
  refine ⟨(opNorm_product h.upper g.upper).trans hd₀,
    (opNorm_product h.lower g.lower).trans hd₀, ?_, ?_, ?_⟩
  · have h₀ : A * B * e - e * (a * b) =
        A * (B * e - e * b) + (A * e - e * a) * b := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [h₀]
    refine (norm_add_le _ _).trans ((add_le_add
      (opNorm_product h.upper g.right) (opNorm_product h.right g.lower)).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hc hd) hu]
  · have h₀ : eᴴ * (A * B) - a * b * eᴴ =
        (eᴴ * A - a * eᴴ) * B + a * (eᴴ * B - b * eᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [h₀]
    refine (norm_add_le _ _).trans ((add_le_add
      (opNorm_product h.left g.upper) (opNorm_product h.lower g.left)).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hc hd) hu]
  · have h₀ : eᴴ * (A * B) * e - a * b =
        (eᴴ * A * e - a) * b + a * (eᴴ * B * e - b) + (eᴴ * A - a * eᴴ) * (B * e - e * b) := by
      have hm : eᴴ * (e * b) = b := by rw [← Matrix.mul_assoc, he, Matrix.one_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hm]
      abel
    rw [h₀]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (opNorm_product h.bias g.lower) (opNorm_product h.lower g.bias)))
      (opNorm_product h.left g.right)).trans ?_)
    exact le_of_eq (by ring)

end ProgramComparison

end

end QuantumSwitch.Accuracy.TwoSided
