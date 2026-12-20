import QuantumSwitch.Haar.Band
import QuantumSwitch.Stinespring.Yoshida.Grouped

/-! # Orthogonality of different Schur shapes, including coincident total contents -/

open Finset Matrix MeasureTheory MvPolynomial QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  {n : ℕ} (ι : K ↪ E)

def includeWord (n : ℕ) : Matrix (Words n E) (Words n K) ℂ :=
  fun a b => if a = ι ∘ b then 1 else 0

theorem include_natural (g : Equiv.Perm (Fin n)) :
    Young.wires E n g * includeWord ι n = includeWord ι n * Young.wires K n g := by
  ext a b
  have he : a ∘ g = ι ∘ b ↔ a = ι ∘ (b ∘ g.symm) := by
    constructor
    · intro h; ext i; simpa using congrFun h (g.symm i)
    · rintro rfl; ext i; simp
  change (Young.wires E n g *ᵥ (fun x => includeWord ι n x b)) a = _
  rw [Young.wires_mul,Matrix.mul_apply]
  simp only [Young.wires_apply,includeWord,he,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true]

theorem include_schur (μ : YoungDiagram) :
    Young.schur E n μ * includeWord ι n = includeWord ι n * Young.schur K n μ :=
  Young.schur_natural _ (include_natural ι) μ

omit [DecidableEq K] in
theorem include_evaluation (a : Words n E) (c : Words n K → ℂ) (V : Frame E) :
    evaluate ι (monC a c) V =
      ((Yoshida.parallelUnitary n V).val *ᵥ (includeWord ι n *ᵥ c)) a := by
  rw [mulVec_mulVec]
  simp only [evaluate,monC_apply,map_sum,map_smul,smul_eq_mul,mon,map_prod,value_X,
    Matrix.mulVec,dotProduct,Matrix.mul_apply,includeWord,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,ite_true]
  exact sum_congr rfl fun b _ => mul_comm _ _

variable [Nonempty E]

theorem coefficients_mean (a b : Words n E) (c d : Words n K → ℂ) :
    (full ι).ip (monC a c) (monC b d) =
      Yoshida.mean (vecMulVec (includeWord ι n *ᵥ d) (star (includeWord ι n *ᵥ c))) b a := by
  change pairing (evaluate ι (monC a c)) (evaluate ι (monC b d)) = _
  rw [pairing,Yoshida.mean,Yoshida.entry_integral (Yoshida.orbit_integrable _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [include_evaluation,Yoshida.orbit,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,vecMulVec_apply,Pi.star_apply,starRingEnd_apply,mul_comm]

theorem mean_off_diagonal (μ : YoungDiagram) (X : CMatrix (Words n E))
    (h₁ : Young.schur E n μ * X = 0) (h₂ : X * Young.schur E n μ = X) :
    Yoshida.mean X = 0 := by
  let σ := State.maximallyMixed (Words n E)
  rw [show Yoshida.mean X = _ from (Yoshida.decoder_twirl σ X).symm]
  apply Yoshida.decoder_record_eq _ _ _ _ (Submodule.zero_mem _)
  intro g
  rw [Matrix.mul_zero,trace_zero,← Yoshida.op_inv]
  change 0 = (Young.wires E n g⁻¹ * X).trace
  conv_rhs => arg 1; arg 2; rw [← h₂]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    (Young.schur_perm _ _ _ _).eq,Matrix.mul_assoc,h₁,Matrix.mul_zero,trace_zero]

end QuantumSwitch.Haar
