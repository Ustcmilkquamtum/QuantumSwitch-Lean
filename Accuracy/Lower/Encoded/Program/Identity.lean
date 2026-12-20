import Accuracy.Lower.Encoded.Program.Activation
import Accuracy.Lower.Encoded.Program.Gain

/-!
# The unprojected two-program map is the exact success subchannel
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

variable {X : Type} [Fintype X] {k m : ℕ} [NeZero k]

omit [NeZero k] in
theorem scaled_product (D R : CMatrix X) (a b : ℂ) :
    (((k : ℂ) / m * (a*b)) • D) * R * (((k : ℂ) / m * (a*b)) • D)ᴴ =
      (((k : ℂ) / m)^2) • (a * conj a) • (b * conj b) • (D * R * Dᴴ) := by
  rw [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [smul_smul,← starRingEnd_apply,map_mul,map_div₀,map_natCast]
  congr 1
  ring

set_option synthInstance.maxSize 4096 in
theorem attempt_exact (hm : 0 < m) (A B : Channel (Fin k) (Fin k)) (τ : Probability) :
    (MatrixMap.ofKraus (attempt k m τ)).comp
        (Program.append (View k) (pairChoi m A B)).map =
      MatrixMap.ofKraus (fun p : ActiveIndex k => success τ (A.kraus p.1) (B.kraus p.2)) := by
  rw [← pieces_map (pairCols_eq A B)]
  apply LinearMap.ext
  intro R
  let F (p : ActiveIndex k) :=
    success τ (A.kraus p.1) (B.kraus p.2) * R *
      (success τ (A.kraus p.1) (B.kraus p.2))ᴴ
  let V := programCols m A ⊗ₖ programCols m B
  change (∑ p : Programs k m × Record k m, pieces V (attempt k m τ) p * R *
    (pieces V (attempt k m τ) p)ᴴ) = ∑ j, F j
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [V,pieces,attempt_choi,scaled_product]
  simp only [← Finset.smul_sum]
  have hg := gain_pair A B m F
  rw [Fintype.card_fin] at hg
  refine Eq.trans (congrArg (fun M => (((k : ℂ) / m)^2) • M) hg) ?_
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [smul_smul,← mul_pow,div_mul_div_comm,mul_comm (k:ℂ) (m:ℂ),div_self (mul_ne_zero hn hk),
    one_pow,one_smul]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
