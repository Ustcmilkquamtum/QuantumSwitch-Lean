import Accuracy.Allocation.Cap.Lift

/-! # Forgetting the flag while retaining a bound on the normalized trace -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Cap
open Score

variable {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq I] in
theorem sum_compression [Fintype D] [DecidableEq D] (P : I → CMatrix D)
    (hp : ∑ x, P x = 1) {B : CMatrix D} (h : 0 ≤ B) :
    B ≤ (Fintype.card I : ℝ) • ∑ x, P x * B * (P x)ᴴ := by
  have ha (x y : I) :
      P x * B * (P y)ᴴ + P y * B * (P x)ᴴ ≤
        P x * B * (P x)ᴴ + P y * B * (P y)ᴴ := by
    have ht := (h.posSemidef.mul_mul_conjTranspose_same (P x-P y)).nonneg
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul] at ht
    rw [← sub_nonneg]
    refine ht.trans_eq ?_
    abel
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => ha x y
  simp only [Finset.sum_add_distrib,← Matrix.mul_sum,← Matrix.sum_mul,
    ← Matrix.conjTranspose_sum,hp,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum] at hs
  rw [← two_smul ℝ,← two_smul ℝ] at hs
  have hi := smul_le_smul_of_nonneg_left hs (by norm_num : 0 ≤ (2:ℝ)⁻¹)
  rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hi

/-- The operator obtained by deleting the second Bell projection
is exactly `k Tr_X B`. This formulation commutes with conjugation on
private records, regardless of the choice of basis for those records. -/
def forget (B : CMatrix (Pair I × A)) : CMatrix (I × A) :=
  (Fintype.card I : ℝ) • ∑ x : I, (put (A := A) x)ᴴ * B * put (A := A) x

theorem forget_pos {B : CMatrix (Pair I × A)} (h : 0 ≤ B) : 0 ≤ forget B :=
  smul_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ))
    (Finset.sum_nonneg fun x _ => (h.posSemidef.conjTranspose_mul_mul_same _).nonneg)

theorem forget_bound {B : CMatrix (Pair I × A)} (h : 0 ≤ B) : B ≤ liftX (forget B) := by
  rw [forget,lift_smul,lift_sum]
  refine (sum_compression (fun x : I => (put (A := A) x : Matrix (Pair I × A) (I × A) ℂ) * (put (A := A) x)ᴴ)
    put_cover h).trans (smul_le_smul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum fun x hx => ?_
  have hi : (put (A := A) x)ᴴ * B * put (A := A) x ≤ ∑ y : I, (put (A := A) y)ᴴ * B * put (A := A) y :=
    Finset.single_le_sum (f := fun y : I => (put (A := A) y)ᴴ * B * put (A := A) y)
      (fun y _ => (h.posSemidef.conjTranspose_mul_mul_same _).nonneg) hx
  have ht := ((sub_nonneg.mpr hi).posSemidef.mul_mul_conjTranspose_same (put (A := A) x)).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at ht
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] at ht ⊢
  exact ht

theorem averaged_forget [Nonempty I] (B : CMatrix (Pair I × A)) :
    averaged (forget B) = partialTraceA B := by
  ext a b
  have hk : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [averaged,forget,← real_smul,Complex.ofReal_natCast,Matrix.smul_apply,
    smul_eq_mul,partialTraceA,Matrix.sum_apply,put_slice,Fintype.sum_prod_type]
  rw [← Finset.mul_sum,inv_mul_cancel_left₀ hk]

omit [DecidableEq I] [DecidableEq A] in
theorem averaged_mono {M N : CMatrix (I × A)} (h : M ≤ N) :
    averaged M ≤ averaged N := by
  rw [averaged,averaged,← sub_nonneg,← smul_sub,← partialTraceA_sub,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,real_smul]
  exact smul_nonneg (by positivity) (partialTraceA_posSemidef (sub_nonneg.mpr h).posSemidef).nonneg

omit [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem averaged_smul (z : ℝ) (M : CMatrix (I × A)) : averaged (z • M) = z • averaged M := by
  rw [averaged,averaged,← real_smul,partialTraceA_smul,smul_comm,real_smul]

end QuantumSwitch.Accuracy.Allocation.Cap
