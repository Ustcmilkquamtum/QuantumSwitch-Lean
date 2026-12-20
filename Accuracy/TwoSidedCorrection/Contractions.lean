import Accuracy.TwoSidedCorrection.BlockMoment
import Mathlib.Tactic.Ring

/-!
# All six contractions of the fourth-moment tensor

Equation (91) uses the indicated orientations of the two 3-cycles. The
bounds here follow from finite sums and weighted Cauchy–Schwarz. In
particular the reverse cycle is controlled without using interpolation
for partial transposition or a lower bound on the sender support.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix Finset
open scoped ComplexOrder

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

abbrev Tensor3 (ι : Type*) := ι → ι → ι → ι → ι → ι → ℂ

def qAce (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e a c e
def qCea (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e c e a
def qEac (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e e a c
def qCae (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e c a e
def qAec (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e a e c
def qEca (T : Tensor3 ι) : ℂ := ∑ a, ∑ c, ∑ e, T a c e e c a

private theorem single_sum_bound {X : ι → ℂ} {B : ℝ}
    (h : ∀ i, ‖X i‖ ≤ B) :
    ‖∑ i, X i‖ ≤ (Fintype.card ι : ℝ) * B :=
  (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := univ) fun i _ => h i)

private theorem double_sum_bound {X : ι → ι → ℂ} {B : ℝ}
    (h : ∀ i j, ‖X i j‖ ≤ B) :
    ‖∑ i, ∑ j, X i j‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  rw [pow_two, mul_assoc]
  exact single_sum_bound fun i => single_sum_bound (h i)

private theorem triple_sum_bound {X : ι → ι → ι → ℂ} {B : ℝ}
    (h : ∀ i j k, ‖X i j k‖ ≤ B) :
    ‖∑ i, ∑ j, ∑ k, X i j k‖ ≤ (Fintype.card ι : ℝ) ^ 3 * B := by
  rw [pow_succ', mul_assoc]
  exact single_sum_bound fun i => double_sum_bound (h i)

namespace BlockMoment

variable {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ} (h : BlockMoment ρ H μ)

include h

theorem qAce_bound :
    ‖qAce (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) ^ 3 * μ :=
  triple_sum_bound fun a c e => h.entry_bound a c e a c e

theorem qCae_bound :
    ‖qCae (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * μ := by
  unfold qCae
  rw [show (∑ a, ∑ c, ∑ e, tensor ρ H a c e c a e) =
      ∑ a, ∑ e, ∑ c, tensor ρ H a c e c a e from
        sum_congr rfl fun a _ => sum_comm]
  exact double_sum_bound fun a e => (norm_sum_le _ _).trans (h.transposition_row a e)

theorem qAec_bound :
    ‖qAec (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * μ := by
  have heq : qAec (tensor ρ H) = star (qCae (tensor ρ H)) := by
    have hterm (a c e : ι) :
        tensor ρ H a c e a e c = star (tensor ρ H c e a e c a) := by
      rw [tensor, tensor, ← tau_adjoint h.positive]
      simp only [conjTranspose_mul, h.adjoint, h.square_adjoint, Matrix.mul_assoc]
    simp only [qAec, qCae, hterm, star_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_comm
  rw [heq, norm_star]
  exact h.qCae_bound

theorem qEca_bound :
    ‖qEca (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * μ := by
  have hterm (c e : ι) :
      ∑ a, tensor ρ H a c e e c a = tau ρ (square H c c * square H e e) := by
    have hstep (a : ι) :
        tensor ρ H a c e e c a = tau ρ (square H c c * (H e a * H a e)) := by
      rw [tensor, Matrix.mul_assoc, tau_cycle (h.comm a e), Matrix.mul_assoc]
    simp only [hstep, ← tau_sum, ← Matrix.mul_sum]
    rfl
  unfold qEca
  rw [sum_comm, show (∑ c, ∑ a, ∑ e, tensor ρ H a c e e c a) =
      ∑ c, ∑ e, ∑ a, tensor ρ H a c e e c a from sum_congr rfl fun c _ => sum_comm]
  refine double_sum_bound fun c e => ?_
  rw [hterm]
  exact h.diagonal_product c e

theorem qCea_eq : qCea (tensor ρ H) = (Fintype.card ι : ℂ) * μ := by
  have hrow (a : ι) : (∑ c, ∑ e, tensor ρ H a c e c e a) = (μ : ℂ) := by
    rw [← h.moment a]
    have hmul : square (square H) = blockMul (blockMul H (square H)) H := by
      unfold square
      rw [← blockMul_assoc H H H, ← blockMul_assoc]
    rw [hmul]
    simp only [tensor, blockMul, Matrix.sum_mul, tau_sum, square]
    exact sum_comm
  simp only [qCea, hrow, sum_const, card_univ, nsmul_eq_mul]

theorem qCea_bound (hμ : 0 ≤ μ) :
    ‖qCea (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) * μ := by
  rw [h.qCea_eq, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hμ]

/-- The reverse cycle. Each of the three summands in the pointwise
bound has only two indices. Summing over the unused index costs one d. -/
theorem qEac_bound :
    ‖qEac (tensor ρ H)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * μ := by
  let S (c a : ι) := second ρ (square H c a)
  let F (a e : ι) := fourth ρ (H a e)
  let d := (Fintype.card ι : ℝ)
  have hS : (∑ a, ∑ c, ∑ _e : ι, S c a) = d ^ 2 * μ := by
    rw [sum_comm]
    simp only [S, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, h.second_row]
    unfold d
    ring
  have hF (a : ι) : ∑ e, F a e ≤ μ := h.fourth_row a
  have h₁ : (∑ a, ∑ _c : ι, ∑ e, F a e) ≤ d ^ 2 * μ := by
    refine (sum_le_sum (s := univ) fun a _ =>
      sum_le_sum (s := (univ : Finset ι)) fun _ _ => hF a).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, d, pow_two, mul_assoc, le_refl]
  have h₂ : (∑ _a : ι, ∑ c, ∑ e, F c e) ≤ d ^ 2 * μ := by
    refine (sum_le_sum (s := (univ : Finset ι)) fun _ _ =>
      sum_le_sum (s := univ) fun c _ => hF c).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, d, pow_two, mul_assoc, le_refl]
  have hx (a c e : ι) : 4 * ‖tensor ρ H a c e e a c‖ ≤ 2 * S c a + F c e + F a e := by
    simpa only [tensor, h.adjoint, S, F] using
      triple_bound_fourth h.positive (h.comm a e) (square H c a) (H e c)
  have hsum := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun c _ =>
    sum_le_sum (s := univ) fun e _ => hx a c e
  simp only [sum_add_distrib, ← Finset.mul_sum, hS] at hsum
  have htri : ‖qEac (tensor ρ H)‖ ≤ ∑ a, ∑ c, ∑ e, ‖tensor ρ H a c e e a c‖ :=
    (norm_sum_le _ _).trans (sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun c _ => norm_sum_le _ _))
  change ‖qEac (tensor ρ H)‖ ≤ d ^ 2 * μ
  linarith only [hsum, htri, h₁, h₂]

end BlockMoment

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
