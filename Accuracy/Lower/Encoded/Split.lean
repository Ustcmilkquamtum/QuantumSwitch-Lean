import Accuracy.Lower.Encoded.Live

/-! # Exact Kraus comparison of the four activated subsets -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

variable {P : Probability} {k : ℕ}

theorem success_residue (h : P.p ≤ 1/4) (M N : CMatrix (Fin k)) :
    success (conditional P h) M N * attenuate (residue P) =
      dress both (coefficient P both) (switchOp M N) := by
  ext y x
  rw [success,attenuate,Matrix.mul_diagonal,dress_apply,dress_apply]
  by_cases hy : y.2.1 = flips both x.2.1
  · rw [ite_eq_left hy,ite_eq_left hy,mul_right_comm,← Complex.ofReal_mul,amplitude_both h]
  · simp [hy]

theorem fail_residue (h : P.p ≤ 1/4) :
    (fail (k := k) (conditional P h)) * attenuate (residue P) =
      dress neither (coefficient P neither) (switchOp 1 1) := by
  have hf (L : Label) : flips neither L = L := by simp [flips,neither]
  rw [fail,attenuate,Matrix.diagonal_mul_diagonal]
  ext ⟨b,y,j⟩ ⟨c,x,i⟩
  rw [Matrix.diagonal_apply,dress_apply,switchOp_apply,hf]
  by_cases he : y = x <;> by_cases hb : b = c <;> by_cases hj : j = i <;>
    simp [he,hb,hj]
  have h₀ := congrArg Complex.ofReal (amplitude_none h x.1)
  simpa only [Complex.ofReal_mul,apply_ite,Complex.ofReal_one,ite_mul,one_mul] using h₀

def pass (P : Probability) (ρ : CMatrix (View k)) :=
  attenuate (residue P) * ρ * (attenuate (residue P))ᴴ

theorem pass_eq (h : P.p ≤ 1/4) (A B : Active k) (ρ : CMatrix (View k)) :
    (tapB P h k).branch B false ((tapA P k).branch A false ρ) = pass P ρ := by
  simp only [Tap.branch,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_unique,pass,← step_none h,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def singles (h : P.p ≤ 1/4) (A B : Active k) (ρ : CMatrix (View k)) :=
  (tapA P k).branch A true ρ + (tapB P h k).branch B true ((tapA P k).branch A false ρ)

private theorem pull (M N ρ : CMatrix (View k)) :
    M * (N * ρ * Nᴴ) * Mᴴ = (M*N) * ρ * (M*N)ᴴ := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem exact_split (h : P.p ≤ 1/4) (A B : Active k) (ρ : CMatrix (View k)) :
    (qSwitch (oracle P 0 A) (oracle P 1 B)).map ρ =
      singles h A B ρ + (target (conditional P h) A B).map (pass P ρ) := by
  rw [ideal_oracle]
  simp only [MatrixMap.ofKraus,singles,Tap.branch,target,targetOps,pass,
    LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_unique,Fintype.sum_prod_type,Fintype.sum_option,
    operations,Option.elim_none,Option.elim_some,Option.isSome_none,Option.isSome_some,
    pull,success_residue h,fail_residue h,stepA,stepB h,onlyA,onlyB,neither,both]
  simp only [Finset.sum_add_distrib]
  abel

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
