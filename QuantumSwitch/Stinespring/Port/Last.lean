import QuantumSwitch.Stinespring.Port.Central
import QuantumSwitch.Stinespring.Port.Fidelity
import QuantumSwitch.Young.Bell.Last

/-!
# Last-port compression and the Bell eigenvalue

The last port gives a standard indexing of all the occupied positions.
On a pair of adjacent diagrams, the inverse square root contributes the
inverse square root of 1 plus the added content divided by d. This formula
also covers vanishing eigenvalues.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young Young.Bell
open scoped Kronecker

noncomputable section

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def compressLast (B : CMatrix (Sender T (n+1))) : CMatrix (Words n T) :=
  (lastPort T n)ᴴ * B * lastPort T n

theorem last_entry (B : CMatrix (Sender T (n+1))) (x y : Words n T) :
    compressLast T n B x y =
      compressed (Fin.last n) B ((remaining T n).symm x) ((remaining T n).symm y) := by
  simp only [compressLast, compressed, Matrix.mul_apply, Matrix.conjTranspose_apply,
    lastPort, Matrix.submatrix_apply, id_eq]

theorem last_trace (B : CMatrix (Sender T (n+1))) :
    ((compressLast T n B)ᴴ * compressLast T n B).trace =
      ((compressed (Fin.last n) B)ᴴ * compressed (Fin.last n) B).trace := by
  rw [Matrix.trace, Matrix.trace]
  refine Fintype.sum_equiv (remaining T n).symm _ _ fun x => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (remaining T n).symm _ _ fun y => ?_
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, last_entry]

def compressedFilter (c : YoungDiagram → ℝ) : CMatrix (Words n T) :=
  compressLast T n (inverse T (n+1) * lift (central T (n+1) c))

def height (d : ℕ) (μ ν : YoungDiagram) : ℝ := 1 + ((total ν - total μ : ℤ) : ℝ) / d

def component (μ ν : YoungDiagram) : Matrix (Sender T (n+1)) (Words n T) ℂ :=
  lift (schur T (n+1) ν) * lastPort T n * schur T n μ

variable [Nonempty T]

theorem inverse_component (μ ν : YoungDiagram) :
    inverse T (n+1) * component T n μ ν =
      ((Real.sqrt (height (Fintype.card T) μ ν) : ℂ)⁻¹) • component T n μ ν := by
  rw [← InverseRoot.value_eq]
  apply InverseRoot.eigen
  rw [height]
  push_cast
  exact_mod_cast lastPort_eigen (T := T) (n := n) μ ν

theorem compressedFilter_apply (c : YoungDiagram → ℝ) (μ : YoungDiagram) :
    compressedFilter T n c * schur T n μ =
      ∑ ν ∈ shapes (n+1), ((c ν : ℂ) * (Real.sqrt (height (Fintype.card T) μ ν) : ℂ)⁻¹) •
        ((lastPort T n)ᴴ * component T n μ ν) := by
  rw [compressedFilter, compressLast, lift_central, Matrix.mul_sum, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have h := inverse_component T n μ ν
  unfold component at h ⊢
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h, Matrix.mul_smul, smul_smul]

theorem fidelity_last (c : YoungDiagram → ℝ) (hn : 0 < n+1)
    (hc : ((central T (n+1) c)ᴴ * central T (n+1) c).trace = 1) :
    fidelity (Program.decode (retrieve (measurement T (n+1) hn) T) (resource _ hc).state) =
      (Fintype.card T : ℂ)⁻¹ * ((↑(n+1 : ℕ) : ℂ) *
        ((compressedFilter T n c)ᴴ * compressedFilter T n c).trace) := by
  rw [fidelity_contraction, compressedFilter, last_trace]
  exact congrArg ((Fintype.card T : ℂ)⁻¹ * ·)
    (sum_compressed _ (gamma_central T (n+1) c) (central_perm T (n+1) c) (Fin.last n))

end

end QuantumSwitch.Port
