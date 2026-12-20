import Paper.Lower.Flags.Probe

/-!
# Exact clean-switch signal as the trace of two Gram matrices
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open QuantumSwitch.Haar (order0 order1 gram0 gram1 StiefelArray)

variable {K R : Type} [Fintype K] [Fintype R]

omit [Fintype R] in
theorem gram_col (M : Matrix K R ℂ) (i : R) :
    Mᴴ *ᵥ (fun p => M p i) = fun j => (Mᴴ * M) j i := by
  funext j
  rfl

theorem gram_pair (M N : Matrix K R ℂ) :
    ∑ i, overlap (fun j => (Nᴴ*N) j i) (fun j => (Mᴴ*M) j i) =
      ((Mᴴ * M) * (Nᴴ * N)).trace := by
  rw [Matrix.trace_mul_comm]
  have hn : (Nᴴ*N)ᴴ = (Nᴴ*N) := by simp
  convert congrArg (fun A => (A * (Mᴴ*M)).trace) hn using 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,overlap]

theorem ideal_entry [DecidableEq K] [Nonempty R] (W V : StiefelArray K R) (i j : R) :
    ((rankOneMatrix (wave (switchOp (block W i) (block V j)) (probe K)) *
      observable W V).trace).re =
      (overlap (fun p => gram1 W V p (i,j)) (fun p => gram0 W V p (i,j))).re /
        (Fintype.card R : ℝ)^2 := by
  rw [observable_pure,probe_pick0,probe_pick1,Matrix.mulVec_smul,Matrix.mulVec_smul,
    gram_col,gram_col,overlap_smul_left,overlap_smul_right,← mul_assoc,coeff_square]
  unfold gram0 gram1
  have ha : (2:ℂ)⁻¹ * ((Fintype.card R : ℂ)^2)⁻¹ =
      (((2:ℝ)⁻¹ * ((Fintype.card R : ℝ)^2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [ha,Complex.re_ofReal_mul]
  ring

theorem ideal {T : Register} [Nonempty R] (W V : StiefelArray T R)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    expect (qSwitch (clean W hw) (clean V hv)).map (probe T) (observable W V) =
      ((gram0 W V * gram1 W V).trace).re / (Fintype.card R : ℝ)^2 := by
  rw [qSwitch_map_eq_ofKraus _ _ (K := block W) (L := block V) rfl rfl,expect,
    reference_kraus,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  simp only [ideal_entry,Fintype.sum_prod_type]
  rw [gram0,gram1,← gram_pair]
  simp only [Fintype.sum_prod_type,Complex.re_sum,Finset.sum_div]

end

end QuantumSwitch.Paper.Lower.Flags
