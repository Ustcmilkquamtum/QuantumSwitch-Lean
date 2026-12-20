import Paper.Lower.Reverse.PortAction

/-!
# Collective test estimate with explicit high-row residual
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix Young Young.Bell
open scoped Kronecker Matrix.Norms.L2Operator

variable {n : ℕ} {T S G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [DecidableEq S] [Fintype S] [Fintype G]

def short (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :=
  rowCut T n (32 * Fintype.card T)

def excess (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) : CMatrix (Words n T) :=
  1 - short T n

omit [Nonempty T] in
theorem excess_adj : (excess T n)ᴴ = excess T n := by
  rw [excess, short, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rowCut_adjoint]

omit [Nonempty T] in
theorem excess_square : excess T n * excess T n = excess T n := by
  rw [excess, short, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, rowCut_square, sub_self, sub_zero]

theorem short_norm :
    let B := (1 : CMatrix T) ⊗ₖ short T n
    ‖B * Γ T n * B‖ ≤ 33 := by
  have h : 0 < Fintype.card T := Fintype.card_pos
  have hd : 0 < (Fintype.card T : ℝ) := by exact_mod_cast h
  refine (row_bound T n (32 * Fintype.card T) (by omega)).trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  push_cast
  linarith

variable (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)

include hz

theorem short_eq (v : Vec S T G) :
    let B := (1 : CMatrix T) ⊗ₖ short T n
    overlap v ((paired e hz).act (B * Γ T n * B) v) =
      ((∑ i, weight (link z (e i) ((ports e).act (short T n) v)) : ℝ) : ℂ) := by
  intro B
  have ha : Bᴴ = B := by
    simp [B, short, conjTranspose_kronecker, rowCut_adjoint]
  rw [Matrix.mul_assoc, Block.act_mul, Block.act_adjoint, ha, Block.act_mul,
    paired_collective, overlap_sum_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(link_projector (hz i).symm).expectation]
  rw [show (paired e hz).act B v = _ from paired_id e hz (short T n) v]

theorem short_sum (v : Vec S T G) :
    ∑ i, weight (link z (e i) ((ports e).act (short T n) v)) ≤ 33 * weight v := by
  let B := (1 : CMatrix T) ⊗ₖ short T n
  have hh := (paired e hz).overlap_bound (B * Γ T n * B) v
  rw [short_eq e hz, Complex.ofReal_re] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right short_norm (weight_nonneg _))

theorem collective (v : Vec S T G) :
    ∑ i, weight (link z (e i) v) ≤
      66 * weight v + 2 * (n : ℝ) * weight ((ports e).act (excess T n) v) := by
  let u := (ports e).act (short T n) v
  let w := (ports e).act (excess T n) v
  have he : u + w = v := by
    unfold u w
    rw [excess, Block.act_sub, Block.act_one, add_comm, sub_add_cancel]
  calc
    _ ≤ ∑ i, 2 * (weight (link z (e i) u) + weight w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← he, map_add]
      exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ((link_projector (hz i).symm).bound w)) (by norm_num))
    _ = 2 * ((∑ i, weight (link z (e i) u)) + (n : ℝ) * weight w) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (33 * weight v + (n : ℝ) * weight w) :=
      mul_le_mul_of_nonneg_left (add_le_add (short_sum e hz v) le_rfl) (by norm_num)
    _ = _ := by unfold w; ring

end

end QuantumSwitch.Paper.Lower.Reverse
