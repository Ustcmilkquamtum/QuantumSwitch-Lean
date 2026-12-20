import Accuracy.TwoSidedCorrection.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The complete second-order expansion with a uniform remainder

Accuracy note, Draft 2, equations (95) and (109). The input and output
embeddings are explicit rectangular matrices. In applications L₀ and R₀
are unperturbed embeddings and L₁,R₁ contain the exterior corrections.
G is first order and D is second order. No bound of order t on the
uncompressed matrix G is required.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq γ]

/-- Numerator of the overlap, through degree two. -/
def numerator₂ (G D : Matrix α α ℂ) (L₀ L₁ : Matrix β α ℂ) (R₀ R₁ : Matrix α γ ℂ) :
    Matrix β γ ℂ :=
  L₀ * R₀ +
  (L₁ * R₀ + L₀ * G * R₀ + L₀ * R₁) +
  (L₁ * G * R₀ + L₀ * D * R₀ + (2⁻¹ : ℂ) • (L₀ * G * G * R₀) +
    L₁ * R₁ + L₀ * G * R₁)

omit [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq γ] in
/-- The finite products discarded when the exponential has already been
truncated to second order in the total generator G+D. -/
theorem truncation_identity (G D : Matrix α α ℂ) (L₀ L₁ : Matrix β α ℂ)
    (R₀ R₁ : Matrix α γ ℂ) :
    let A := G + D
    let L := L₀ + L₁
    let R := R₀ + R₁
    L * R + L * A * R + (2⁻¹ : ℂ) • (L * A * A * R) - numerator₂ G D L₀ L₁ R₀ R₁ =
      L₀ * D * R₁ + L₁ * (D * R₀) + L₁ * A * R₁ +
        (2⁻¹ : ℂ) • ((L * A - L₀ * G) * (A * R) + L₀ * G * (A * R - G * R₀)) := by
  intro A L R
  have sq : (L * A - L₀ * G) * (A * R) + L₀ * G * (A * R - G * R₀) =
      L * A * A * R - L₀ * G * G * R₀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [sq, smul_sub]
  simp only [A, L, R, numerator₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- One and two insertion estimates at either edge. The last field uses
two generator insertions to the right of the exponential tail. -/
structure EdgeBounds (G D : Matrix α α ℂ) (L₀ L₁ : Matrix β α ℂ)
    (R₀ R₁ : Matrix α γ ℂ) (u w : ℝ) : Prop where
  left : ‖L₁‖ ≤ u
  right : ‖R₁‖ ≤ u
  leftG : ‖L₀ * G‖ ≤ u
  rightG : ‖G * R₀‖ ≤ u
  leftD : ‖L₀ * D‖ ≤ w
  rightD : ‖D * R₀‖ ≤ w
  leftA : ‖L₁ * (G + D)‖ ≤ w
  rightA : ‖(G + D) * R₁‖ ≤ w
  second : ‖(G + D) * (G * R₀)‖ ≤ w

private theorem mul_bound {A : Matrix β α ℂ} {B : Matrix α γ ℂ} {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- A finite estimate for the full remainder in (95) and (109). -/
theorem numerator_remainder [Nonempty α] (G D : Matrix α α ℂ)
    (L₀ L₁ : Matrix β α ℂ) (R₀ R₁ : Matrix α γ ℂ) {u w B : ℝ}
    (e : EdgeBounds G D L₀ L₁ R₀ R₁ u w)
    (hB : ‖G + D‖ ≤ B) :
    ‖(L₀ + L₁) * NormedSpace.exp (G + D) * (R₀ + R₁) - numerator₂ G D L₀ L₁ R₀ R₁‖ ≤
      (5 * u + 2 * w) * w + (u + 2 * w) * Real.exp B * ((1 + 2 * B) * w) := by
  let A := G + D
  let L := L₀ + L₁
  let R := R₀ + R₁
  have hu := (norm_nonneg _).trans e.left
  have hw := (norm_nonneg _).trans e.leftD
  have hBB := (norm_nonneg _).trans hB
  have hdL : ‖L * A - L₀ * G‖ ≤ 2 * w := by
    have heq : L * A - L₀ * G = L₀ * D + L₁ * A := by
      rw [show L = L₀ + L₁ by rfl, Matrix.add_mul,
        show L₀ * A = L₀ * G + L₀ * D by rw [← Matrix.mul_add]]
      abel
    rw [heq, two_mul]
    exact (norm_add_le _ _).trans (add_le_add e.leftD e.leftA)
  have hdR : ‖A * R - G * R₀‖ ≤ 2 * w := by
    have heq : A * R - G * R₀ = D * R₀ + A * R₁ := by
      rw [show R = R₀ + R₁ by rfl, Matrix.mul_add,
        show A * R₀ = G * R₀ + D * R₀ by rw [← Matrix.add_mul]]
      abel
    rw [heq, two_mul]
    exact (norm_add_le _ _).trans (add_le_add e.rightD e.rightA)
  have hL : ‖L * A‖ ≤ u + 2 * w := by
    linarith only [e.leftG, hdL, norm_sub_norm_le (L * A) (L₀ * G)]
  have hR : ‖A * R‖ ≤ u + 2 * w := by
    linarith only [e.rightG, hdR, norm_sub_norm_le (A * R) (G * R₀)]
  have hAR : ‖A * A * R‖ ≤ (1 + 2 * B) * w := by
    have heq : A * A * R = A * (G * R₀) + A * (A * R - G * R₀) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add e.second (mul_bound hB hdR))).trans
      (le_of_eq (by ring))
  have htail : ‖L * NormedSpace.exp A * R -
      (L * R + L * A * R + (2⁻¹ : ℂ) • (L * A * A * R))‖ ≤
      (u + 2 * w) * Real.exp B * ((1 + 2 * B) * w) := by
    refine (exp_compressed_remainder A L R).trans ?_
    exact mul_le_mul (mul_le_mul hL (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le
      (by positivity)) hAR (norm_nonneg _) (by positivity)
  have hlow : ‖L * R + L * A * R + (2⁻¹ : ℂ) • (L * A * A * R) -
      numerator₂ G D L₀ L₁ R₀ R₁‖ ≤ (5 * u + 2 * w) * w := by
    rw [truncation_identity]
    have hlin := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add (mul_bound e.leftD e.right) (mul_bound e.left e.rightD)))
        (mul_bound e.leftA e.right))
    have hsq := (norm_add_le _ _).trans (add_le_add (mul_bound hdL hR) (mul_bound e.leftG hdR))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_inv, Complex.norm_two]
    exact (add_le_add hlin (mul_le_mul_of_nonneg_left hsq (by norm_num :
      0 ≤ (2 : ℝ)⁻¹))).trans (le_of_eq (by ring))
  have hboth := (norm_add_le _ _).trans (add_le_add htail hlow)
  rw [sub_add_sub_cancel, add_comm] at hboth
  exact hboth

/-- Packaging all constants into one uniform cubic bound. -/
theorem numerator_cubic [Nonempty α] (G D : Matrix α α ℂ)
    (L₀ L₁ : Matrix β α ℂ) (R₀ R₁ : Matrix α γ ℂ) {t C B : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C)
    (e : EdgeBounds G D L₀ L₁ R₀ R₁ (C * t) (C * t ^ 2))
    (hB : ‖G + D‖ ≤ B) :
    ‖(L₀ + L₁) * NormedSpace.exp (G + D) * (R₀ + R₁) - numerator₂ G D L₀ L₁ R₀ R₁‖ ≤
      (7 + 3 * Real.exp B * (1 + 2 * B)) * C ^ 2 * t ^ 3 := by
  have hBB := (norm_nonneg _).trans hB
  have ht2 : C * t ^ 2 ≤ C * t :=
    mul_le_mul_of_nonneg_left (by nlinarith only [ht, ht1]) hC
  refine (numerator_remainder G D L₀ L₁ R₀ R₁ e hB).trans ?_
  calc
    _ ≤ (5 * (C * t) + 2 * (C * t)) * (C * t ^ 2) +
        (C * t + 2 * (C * t)) * Real.exp B * ((1 + 2 * B) * (C * t ^ 2)) := by
      gcongr
    _ = _ := by ring

end

end QuantumSwitch.Accuracy.TwoSided
