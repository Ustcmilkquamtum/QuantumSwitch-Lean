import Accuracy.Lower.Past.Wave
import Paper.Lower.Reverse.Residual

/-!
# Bell-test sum after the row cutoff at 256 times the data dimension
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Vec link paired ports paired_collective paired_id link_projector)
open QuantumSwitch.Young QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {T S G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [DecidableEq S] [Fintype S] [Fintype G]

def below (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :=
  rowCut T n (256 * Fintype.card T)

def above (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) : CMatrix (Words n T) :=
  1 - below T n

theorem below_norm :
    let B := (1 : CMatrix T) ⊗ₖ below T n
    ‖B * Γ T n * B‖ ≤ 257 := by
  have h : 0 < Fintype.card T := Fintype.card_pos
  have hd : 0 < (Fintype.card T : ℝ) := by exact_mod_cast h
  refine (row_bound T n (256 * Fintype.card T) (by omega)).trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  push_cast
  linarith

variable (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)

include hz

theorem below_eq (v : Vec S T G) :
    let B := (1 : CMatrix T) ⊗ₖ below T n
    overlap v ((paired e hz).act (B * Γ T n * B) v) =
      ((∑ i, weight (link z (e i) ((ports e).act (below T n) v)) : ℝ) : ℂ) := by
  intro B
  have ha : Bᴴ = B := by
    simp [B, below, conjTranspose_kronecker, rowCut_adjoint]
  rw [Matrix.mul_assoc, Reverse.Block.act_mul, Reverse.Block.act_adjoint, ha, Reverse.Block.act_mul,
    paired_collective, overlap_sum_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(link_projector (hz i).symm).expectation]
  rw [show (paired e hz).act B v = _ from paired_id e hz (below T n) v]

theorem below_sum (v : Vec S T G) :
    ∑ i, weight (link z (e i) ((ports e).act (below T n) v)) ≤ 257 * weight v := by
  let B := (1 : CMatrix T) ⊗ₖ below T n
  have hh := (paired e hz).overlap_bound (B * Γ T n * B) v
  rw [below_eq e hz, Complex.ofReal_re] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right below_norm (weight_nonneg _))

theorem cutoff_sum (v : Vec S T G) :
    ∑ i, weight (link z (e i) v) ≤
      514 * weight v + 2 * (n : ℝ) * weight ((ports e).act (above T n) v) := by
  let u := (ports e).act (below T n) v
  let w := (ports e).act (above T n) v
  have he : u + w = v := by
    unfold u w
    rw [above, Reverse.Block.act_sub, Reverse.Block.act_one, add_comm, sub_add_cancel]
  calc
    _ ≤ ∑ i, 2 * (weight (link z (e i) u) + weight w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← he, map_add]
      exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ((link_projector (hz i).symm).bound w)) (by norm_num))
    _ = 2 * ((∑ i, weight (link z (e i) u)) + (n : ℝ) * weight w) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (257 * weight v + (n : ℝ) * weight w) :=
      mul_le_mul_of_nonneg_left (add_le_add (below_sum e hz v) le_rfl) (by norm_num)
    _ = _ := by unfold w; ring

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
