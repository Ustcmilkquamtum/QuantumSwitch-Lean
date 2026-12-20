import Accuracy.Lower.Encoded.Program.Filtered
import Accuracy.Lower.Encoded.Program.Comparison

/-!
# A dimension-independent reduction to Bell contractions and Schur tails
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {k : ℕ}

def idleError (τ : Probability) (_ : Unit) : CMatrix (View k) := 1 - fail τ

theorem fail_shift (τ : Probability) :
    shift (idleError (k := k) τ) (fun _ => 1) = fun _ => fail τ := by
  funext i
  simp only [shift,idleError,one_smul,sub_sub_cancel]

theorem idle_self (τ : Probability) :
    (meanOp (idleError (k := k) τ) (fun _ => 1))ᴴ =
      meanOp (idleError (k := k) τ) (fun _ => 1) := by
  rw [meanOp,Fintype.sum_unique,map_one,one_smul,idleError,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,fail,Matrix.diagonal_conjTranspose]
  congr 2
  funext x
  split <;> simp_all

theorem idle_size (τ : Probability) : Limited (τ.p^2) (idleError (k := k) τ) := by
  intro v
  rw [Fintype.sum_unique,idleError,Matrix.sub_mulVec,Matrix.one_mulVec,weight,weight,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply,fail,Matrix.mulVec_diagonal]
  split
  · have hh : 1 - τ.a ≤ τ.p := by
      nlinarith only [τ.a_sq,mul_nonneg τ.a_nonneg (sub_nonneg.mpr τ.a_le)]
    rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr τ.a_le),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr τ.a_le) hh _)
      (sq_nonneg _)
  · simp only [one_mul,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
    positivity

theorem decoder_bound {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
    (τ : Probability) (K : I → Matrix (View k) (View k × H) ℂ) (P : CMatrix H)
    {a w : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hw : 1 ≤ w)
    (hK : Limited (w^2) K) (hP : Pᴴ = P) (hP₂ : P * P = P)
    (hf : Limited a (filtered K P))
    (A B : Channel (Fin k) (Fin k)) (σ : QIT.State H)
    (he : (MatrixMap.ofKraus K).comp (Program.append (View k) σ).map =
      MatrixMap.ofKraus (fun p : ActiveIndex k => success τ (A.kraus p.1) (B.kraus p.2)))
    {δ : ℝ} (hδ : 0 ≤ δ) (ht : (σ.matrix * (1-P)).trace.re ≤ δ^2) :
    CompleteBound (Program.decode (completeRead (filtered K P) (hf.mono ha₁)) σ)
      (target τ A B) (a^2 + τ.p^2 + 2*w*(w*δ)) := by
  obtain ⟨V,hV⟩ := ProgrammedSwitch.factor σ
  have htarg : (target τ A B).map = MatrixMap.ofKraus
      (Sum.elim (shift (idleError τ) (fun _ => 1))
        (fun p : ActiveIndex k => success τ (A.kraus p.1) (B.kraus p.2))) := by
    rw [fail_shift]
    rfl
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  refine comparison (complete_read_map (hf.mono ha₁) σ V hV) htarg
    ((pieces_map hV).trans he) (leftover_self V) (idle_self τ)
    ha τ.nonneg hw₀ (mul_nonneg hw₀ hδ) (leftover_size V hV ha ha₁ hf)
    (idle_size τ) (pieces_size (hf.mono (ha₁.trans (one_le_pow₀ hw))) (sq_nonneg _) hV)
    (pieces_size hK (sq_nonneg _) hV) ?_
  rw [mul_pow]
  exact pieces_error hK (sq_nonneg _) hV hP hP₂ ht

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
