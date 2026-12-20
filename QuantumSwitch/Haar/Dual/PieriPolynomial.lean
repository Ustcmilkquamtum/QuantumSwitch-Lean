import QuantumSwitch.Haar.Dual.PieriSum
import QuantumSwitch.Haar.Shapes

/-!
# A polynomial for each positive branch

Writing the transport with its individual arms exhibits the shorter
word on both the row and column registers. Only the column factor needs
to be restricted to the selected alphabet.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {n : ℕ} (ι : K ↪ T)

def shapeCoeff (μ : YoungDiagram) (C : CMatrix (Words n T)) : Poly T K :=
  ∑ a, monC a (schur K n μ *ᵥ (fun z => (C * includeWord ι n)ᴴ z a))

theorem shapeCoeff_mem (μ : YoungDiagram) (C : CMatrix (Words n T)) :
    shapeCoeff ι μ C ∈ shape T K n μ :=
  Submodule.sum_mem _ fun _ _ => shape_mem _ _ _

theorem shapeCoeff_eval (μ : YoungDiagram) {C : CMatrix (Words n T)} (h : Columns ι C)
    (U : Frame T) :
    evaluate ι (shapeCoeff ι μ C) U = (Cᴴ * schur T n μ * rep n U).trace := by
  let L := (C * includeWord ι n)ᴴ
  have he : Cᴴ = includeWord ι n * L := by
    have f := congrArg Matrix.conjTranspose (h.expand ι)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at f
    exact f
  have hc : Commute (schur T n μ) (rep n U) := schur_tensor μ n U.val
  rw [Matrix.mul_assoc, hc.eq, Matrix.trace_mul_comm, Matrix.mul_assoc, he, ← Matrix.mul_assoc
    (schur T n μ), include_schur]
  unfold shapeCoeff evaluate
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  have h₁ := include_evaluation ι a (schur K n μ *ᵥ (fun z => L z a)) U
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc] at h₁
  rw [Matrix.diag_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
  exact h₁

def remove (M : CMatrix (Space T (n+1))) (ν : YoungDiagram) (r : Fin (n+1)) :
    CMatrix (Words n T) :=
  (arm T n r)ᴴ * amp T (schur T (n+1) ν) * (M * arm T n r)

omit [Fintype K] [DecidableEq K] in
theorem remove_columns {M : CMatrix (Space T (n+1))}
    (hs : SelectedColumns ι M) (hc : Equivariant M) (ν : YoungDiagram) (r : Fin (n+1)) :
    Columns ι (remove M ν r) :=
  (hs.arm ι hc r).left ι _

theorem remove_trace (M : CMatrix (Space T (n+1))) (μ ν : YoungDiagram) (r : Fin (n+1))
    (U : Frame T) :
    (Mᴴ * (amp T (schur T (n+1) ν) *
      (arm T n r * schur T n μ * (arm T n r)ᴴ)) * rho (n+1) U).trace =
      ((remove M ν r)ᴴ * schur T n μ * rep n U).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc (amp T _), Matrix.mul_assoc (arm T n r * _),
    arm_rho, ← Matrix.mul_assoc _ (rep n U), ← Matrix.mul_assoc (amp T _),
    ← Matrix.mul_assoc Mᴴ, Matrix.trace_mul_comm _ (arm T n r)ᴴ]
  simp only [remove, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, amp_star,
    schur_adjoint, Matrix.mul_assoc]

def branchPoly (M : CMatrix (Space T (n+1))) (μ ν : YoungDiagram) : Poly T K :=
  (Bell.level (Fintype.card T) μ ν : ℂ)⁻¹ • ∑ r, shapeCoeff ι μ (remove M ν r)

theorem branchPoly_mem (M : CMatrix (Space T (n+1))) (μ ν : YoungDiagram) :
    branchPoly ι M μ ν ∈ shape T K n μ :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => shapeCoeff_mem ι μ _)

theorem branchPoly_eval {M : CMatrix (Space T (n+1))} (hs : SelectedColumns ι M)
    (hc : Equivariant M) (μ ν : YoungDiagram) :
    evaluate ι (branchPoly ι M μ ν) = coeff (rho (n+1)) (positive T n μ ν * M) := by
  funext U
  rw [coeff, Matrix.conjTranspose_mul, positive_star, positive, transport_arms, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  unfold branchPoly evaluate
  rw [map_smul, map_sum]
  congr 1
  exact sum_congr rfl fun r _ => (shapeCoeff_eval ι μ (remove_columns ι hs hc ν r) U).trans
    (remove_trace M μ ν r U).symm

end QuantumSwitch.Haar.Dual
