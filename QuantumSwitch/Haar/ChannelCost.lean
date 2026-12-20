import QuantumSwitch.Haar.ChainGap
import QuantumSwitch.Gaussian.Linear

/-! # Summing the coefficient norms over both environment labels -/

open Finset Matrix MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K R : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem cols_iso (ι : K ↪ E) (U : Frame E) : (cols ι U)ᴴ * cols ι U = 1 := by
  ext i j
  have h := congrArg (fun A : Matrix E E ℂ => A (ι i) (ι j))
    (show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property)
  simpa [cols,Matrix.mul_apply,Matrix.one_apply,ι.injective.eq_iff] using h

variable [Fintype R]

def blockCost (W : StiefelArray K R) : ℝ := ∑ i, ‖opBlock W i‖^2

theorem blockCost_nonneg (W : StiefelArray K R) : 0 ≤ blockCost W :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem blocks_tp (W : StiefelArray K R) (hw : Wᴴ * W = 1) (z : K → ℂ) :
    (∑ i, ∑ c, ‖∑ a, conj (W (c,i) a) * z a‖^2) = lengthSq z := by
  have h := (lengthSq_iso W hw (star z)).trans (star_length z)
  rw [← star_length (W *ᵥ star z)] at h
  rw [sum_comm]
  simpa [lengthSq,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,star_sum] using h

variable [DecidableEq R] [Nonempty K] [Nonempty R] (ι : K ↪ K × R)

def sizeAt (F : Coeffs K R) (Y : Pairs (K × R)) : ℝ :=
  ∑ a, ∑ b, ‖ev ι (F a b) Y‖^2

theorem sizeAt_eq (F : Coeffs K R) (Y : Pairs (K × R)) :
    sizeAt ι F Y = lengthSq (ket (cols ι Y.1) (cols ι Y.2) F) := by
  simp only [sizeAt,ev_apply,lengthSq,ket,Fintype.sum_prod_type]

theorem sizeAt_nonneg (F : Coeffs K R) (Y : Pairs (K × R)) : 0 ≤ sizeAt ι F Y := by
  rw [sizeAt_eq]
  exact lengthSq_nonneg _

theorem coeffA_norm (F : Coeffs K R) (Y : Pairs (K × R)) (j : R) :
    (∑ a, ∑ c, ‖coeffA ι F j a c Y‖^2) ≤
      ‖opBlock (cols ι Y.2) j‖^2 * sizeAt ι F Y := by
  rw [sizeAt,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := lengthSq_mv (opBlock (cols ι Y.2) j)ᴴ (fun b => ev ι (F a b) Y)
  rw [Matrix.l2_opNorm_conjTranspose] at h
  simp only [coeffA_apply]
  exact h

theorem coeffB_norm (F : Coeffs K R) (Y : Pairs (K × R)) :
    (∑ i, ∑ c, ∑ b, ‖coeffB ι F i c b Y‖^2) = sizeAt ι F Y := by
  simp only [coeffB_apply]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  conv_rhs => rw [sizeAt,sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => blocks_tp _ (cols_iso ι Y.1) (fun a => ev ι (F a b) Y)

theorem channelCost_bound (F : Coeffs K R) (Y : Pairs (K × R)) :
    (∑ i, ∑ j, channelCost ι F i j Y) ≤
      (Fintype.card R:ℝ) * (blockCost (cols ι Y.2) + 1) * sizeAt ι F Y := by
  have h : (∑ j, ∑ a, ∑ c, ‖coeffA ι F j a c Y‖^2) ≤
      blockCost (cols ι Y.2) * sizeAt ι F Y := by
    rw [blockCost,sum_mul]
    exact sum_le_sum fun j _ => coeffA_norm _ _ _ _
  simp only [channelCost,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    coeffB_norm]
  exact (add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card R))) le_rfl).trans_eq
    (by ring)

end QuantumSwitch.Haar
