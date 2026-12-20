import Accuracy.Lower.Encoded.Program.Readout

/-!
# The success operator after projecting the program inputs
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype I]
  {K : I → Matrix X (X × H) ℂ} {V : CMatrix H} {σ : QIT.State H} {a : ℝ}

def filtered (K : I → Matrix X (X × H) ℂ) (P : CMatrix H) (i : I) : Matrix X (X × H) ℂ :=
  K i * ((1 : CMatrix X) ⊗ₖ P)

theorem pieces_size (h : Limited a K) (ha : 0 ≤ a) (hV : V * Vᴴ = σ.matrix) :
    Limited a (pieces V K) := by
  simpa only [mul_one] using! (insert_factor (X := X) hV).sequence h ha

theorem pieces_map (hV : V * Vᴴ = σ.matrix) :
    MatrixMap.ofKraus (pieces V K) =
      (MatrixMap.ofKraus K).comp (Program.append X σ).map := by
  rw [ProgrammedSwitch.append_kraus σ V hV,MatrixMap.ofKraus_comp_ofKraus]
  rfl

omit [Fintype I] in
theorem pieces_sub (P : CMatrix H) :
    pieces V (filtered K P) - pieces V K = pieces ((P - 1) * V) K := by
  funext i
  have hc : ((P-1) * V).col i.1 = (P-1) *ᵥ V.col i.1 := rfl
  have hd : ((1 : CMatrix X) ⊗ₖ (P-1)) =
      ((1 : CMatrix X) ⊗ₖ P) - 1 := by
    rw [← show (1 : CMatrix X) ⊗ₖ (1 : CMatrix H) = 1 from Matrix.one_kronecker_one]
    ext x y
    simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,mul_sub]
  rw [Pi.sub_apply,pieces,pieces,pieces,filtered,hc,← insert_action,hd,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc]

theorem projected_loss (hV : V * Vᴴ = σ.matrix) {P : CMatrix H} (hP : Pᴴ = P)
    (hP₂ : P * P = P) :
    ∑ i, weight (((P-1) * V).col i) = (σ.matrix * (1-P)).trace.re := by
  have hp : (P - 1) * (P - 1) = 1-P := by
    rw [Matrix.sub_mul,Matrix.mul_sub,hP₂,Matrix.mul_one,Matrix.one_mul,sub_self,zero_sub,neg_sub]
  rw [← Complex.ofReal_re (∑ i, weight (((P-1)*V).col i)),← column_sum,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,hP,Matrix.conjTranspose_one,
    Matrix.mul_assoc,← Matrix.mul_assoc V,hV,Matrix.trace_mul_comm,
    Matrix.mul_assoc,hp]

theorem pieces_error (h : Limited a K) (ha : 0 ≤ a) (hV : V * Vᴴ = σ.matrix)
    {P : CMatrix H} (hP : Pᴴ = P) (hP₂ : P * P = P) {b : ℝ}
    (hb : (σ.matrix * (1-P)).trace.re ≤ b) :
    Limited (a*b) (pieces V (filtered K P) - pieces V K) := by
  rw [pieces_sub]
  rw [← projected_loss hV hP hP₂] at hb
  exact (insert_limited _ hb).sequence h ha

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
