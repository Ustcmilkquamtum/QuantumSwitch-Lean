import QuantumSwitch.Haar.Dual.FormalTensor
import QuantumSwitch.Haar.Dual.PieriProjection
import QuantumSwitch.Haar.Dual.Comparison

/-!
# Exact shape support of formal coefficients

The orthogonal projection to one ordinary shape is right multiplication
of the symmetric coefficient by its Schur projector. Positive Gram
weights make this support identity an equality of matrices.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {n : ℕ} (ι : K ↪ T) {μ ν : YoungDiagram}

theorem shapeCoeff_coeff (μ : YoungDiagram) {C : CMatrix (Words n T)} (h : Columns ι C) :
    evaluate ι (shapeCoeff ι μ C) = coeff (rep n) (C * schur T n μ) := by
  funext U
  have hc : Commute (schur T n μ) (rep n U) := schur_tensor μ n U.val
  rw [shapeCoeff_eval ι μ h, coeff, Matrix.conjTranspose_mul, schur_adjoint,
    Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (schur T n μ),
    Matrix.mul_assoc]

theorem form_shapes {C : CMatrix (Words n T)} (h : Columns ι C) :
    evaluate ι (form ι C) = fun U => ∑ μ ∈ shapes n, evaluate ι (shapeCoeff ι μ C) U := by
  funext U
  rw [form_eval ι h, coeff]
  simp only [fun μ => shapeCoeff_eval ι μ h U, ← Matrix.trace_sum, ← Matrix.sum_mul,
    ← Matrix.mul_sum, schur_sum, Matrix.mul_one]

variable [Nonempty T]

theorem form_projects {C : CMatrix (Words n T)} (h : Columns ι C) (hμ : μ.card = n) :
    ProjectsShape ι n μ (evaluate ι (form ι C)) (shapeCoeff ι μ C) := by
  refine ⟨shapeCoeff_mem ι _ _,?_⟩
  intro p hp
  rw [form_shapes ι h, pairing_sum (regular_evaluate ι p).continuous
    (F := fun τ => evaluate ι (shapeCoeff ι τ C)) (shapes n)
    (fun τ _ => (regular_evaluate ι _).continuous)]
  symm
  rw [sum_eq_single_of_mem μ (mem_shapes.mpr hμ)]
  · rfl
  · exact fun τ _ hτ => shape_orthogonal ι hp (shapeCoeff_mem ι τ C) (Ne.symm hτ)

theorem shape_support {M : CMatrix (Words n T)} (h : Columns ι M) (hc : Symmetric M)
    (hn : n ≤ Fintype.card T) (hν : ν.card = n) (hq : form ι M ∈ shape T K n ν) :
    schur T n ν * M = M := by
  have hp : ProjectsShape ι n ν (evaluate ι (form ι M)) (form ι M) :=
    ⟨hq,fun _ _ => rfl⟩
  have hz := projection_unique ι (form_projects ι h hν) hp
  have hs : Symmetric (M * schur T n ν - M) :=
    fun g => ((hc g).mul_left (schur_perm _ _ _ g)).sub_left (hc g)
  have he : evaluate ι (shapeCoeff ι ν M - form ι M) =
      coeff (rep n) (M * schur T n ν - M) := by
    have hsub : evaluate ι (shapeCoeff ι ν M - form ι M) =
        evaluate ι (shapeCoeff ι ν M) - evaluate ι (form ι M) := by
      funext U
      simp [evaluate]
    rw [hsub, shapeCoeff_coeff ι ν h, form_eval ι h]
    funext U
    simp only [Pi.sub_apply, coeff, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [he] at hz
  rw [← (mean_commute hc (schur_algebra T n ν)).eq]
  exact sub_eq_zero.mp (symmetric_zero hn hs hz)

theorem shape_tensor {q : Poly T K} (hn : n ≤ Fintype.card T)
    (hν : ν.card = n) (hq : q ∈ shape T K n ν) :
    ∃ M : CMatrix (Words n T), Columns ι M ∧ Symmetric M ∧
      schur T n ν * M = M ∧ form ι M = q := by
  have hh := level_homogeneous (shape_le_level (mem_shapes.mpr hν) hq)
  obtain ⟨M,hM,hc,rfl⟩ := formal_tensor ι hh
  exact ⟨M,hM,hc,shape_support ι hM hc hn hν hq,rfl⟩

theorem projects_scale {f : Func T} {p : Poly T K}
    (h : ProjectsShape ι n μ f p) (c : ℂ) :
    ProjectsShape ι n μ (fun U => c * f U) (c • p) := by
  refine ⟨Submodule.smul_mem _ _ h.1,?_⟩
  intro q hq
  rw [Model.ip_smul, h.2 _ hq, pairing_mul]

end QuantumSwitch.Haar.Dual
