import QuantumSwitch.Haar.SwapPullback

/-!
# Expressing the Gram purity as a two-copy channel trace
-/

open QIT Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Swap

variable {K R I J : Type} [Fintype K] [DecidableEq K] [Fintype I] [Fintype J]

def compose (A : I → CMatrix K) (B : J → CMatrix K) (p : I × J) : CMatrix K :=
  B p.2 * A p.1

omit [DecidableEq K] in
theorem compose_pull (A : I → CMatrix K) (B : J → CMatrix K) (M : CMatrix (K × K)) :
    pull (compose A B) M = pull A (pull B M) := by
  simp only [pull_apply,compose,Fintype.sum_prod_type,Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem compose_tp (A : I → CMatrix K) (B : J → CMatrix K)
    (ha : (∑ i, (A i)ᴴ * A i) = 1) (hb : (∑ j, (B j)ᴴ * B j) = 1) :
    (∑ p, (compose A B p)ᴴ * compose A B p) = 1 := by
  simp only [compose,Fintype.sum_prod_type,Matrix.conjTranspose_mul]
  rw [← ha]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (B _)ᴴ]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hb,Matrix.one_mul]

def against (K : Type) [Fintype K] [DecidableEq K] : CMatrix (K × K) →ₗ[ℂ] ℂ where
  toFun A := (flip K * A).trace
  map_add' A B := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' a A := by rw [Matrix.mul_smul,Matrix.trace_smul]; rfl

theorem against_one : against K 1 = (Fintype.card K : ℂ) := by
  change (flip K * 1).trace = _
  rw [Matrix.mul_one,flip_trace]

theorem against_flip : against K (flip K) = (Fintype.card K : ℂ)^2 := by
  change (flip K * flip K).trace = _
  rw [flip_sq,Matrix.trace_one,Fintype.card_prod,Nat.cast_mul,sq]

theorem against_two (A B : CMatrix K) :
    against K ((A ⊗ₖ B)ᴴ * flip K * (A ⊗ₖ B)) =
      (Bᴴ * A).trace * (Aᴴ * B).trace := by
  change (flip K * _).trace = _
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_assoc,← Matrix.mul_assoc,
    flip_tensor,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]

theorem against_pull (A : I → CMatrix K) :
    against K (pull A (flip K)) =
      ∑ j, ∑ i, ((A j)ᴴ * A i).trace * ((A i)ᴴ * A j).trace := by
  simp only [pull_apply,map_sum,against_two]

variable [Fintype R]

def scale (K R : Type) [Fintype K] [Fintype R] : ℂ :=
  (Fintype.card R : ℂ)^2 / (Fintype.card K : ℂ)

theorem factor_square (K R : Type) [Fintype K] [Fintype R] :
    conj (factor K R) * factor K R = scale K R := by
  rw [Complex.conj_mul',← Complex.ofReal_pow,factor_sq,scale]
  push_cast
  rfl

omit [DecidableEq K] in
theorem gram_entry (W V : StiefelArray K R) (p q : R × R) :
    gram0 W V p q = scale K R *
      ((compose (opBlock W) (opBlock V) p)ᴴ * compose (opBlock W) (opBlock V) q).trace := by
  rw [← factor_square,gram0,order0,Matrix.mul_apply,Matrix.trace,Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    ← starRingEnd_apply,map_mul,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold compose productMap
  simp only [Matrix.of_apply,Matrix.mul_apply]
  ring

theorem gram_trace (W V : StiefelArray K R) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    [Nonempty K] : (gram0 W V).trace = (Fintype.card R : ℂ)^2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,gram_entry]
  rw [← Finset.mul_sum,← Matrix.trace_sum,
    compose_tp _ _ (tp W hw) (tp V hv),Matrix.trace_one,scale,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem gram_square (W V : StiefelArray K R) :
    (gram0 W V * gram0 W V).trace = scale K R ^ 2 *
      against K (pull (opBlock W) (pull (opBlock V) (flip K))) := by
  rw [← compose_pull,against_pull,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,gram_entry,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

end QuantumSwitch.Haar.Swap
