import QuantumSwitch.Young.Bell.SwapTrace
import QuantumSwitch.Young.Transition

/-! # Young branching under partial trace on the tensor representation -/

open QIT Matrix Equiv
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Young.Bell

variable (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ)

def contraction : Compression (onPorts_unitary T (n+1)) (wires_unitary T n)
    (Fintype.card T) where
  L := lastPort T n
  R := (Fintype.card T : ℂ) • (lastPort T n)ᴴ
  left := lastPort_map
  right := by
    intro g
    have he := congrArg Matrix.conjTranspose (lastPort_map (T := T) g⁻¹)
    rw [conjTranspose_mul,conjTranspose_mul,onPorts_unitary T (n+1),
      wires_unitary T n, map_inv (fixLast n) g,inv_inv,inv_inv] at he
    rw [Matrix.mul_smul,Matrix.smul_mul, he]
  unit := by
    rw [Matrix.smul_mul,lastPort_gram]
    ext
    simp [Complex.real_smul]
  swap := by
    intro i
    rw [Matrix.smul_mul,Matrix.smul_mul,lastPort_swap,smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

variable {T n}

theorem contraction_eq (ν : YoungDiagram) :
    (contraction T n).block ν =
      (Fintype.card T : ℂ) • ((lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) *
        lastPort T n) := by
  rw [amplify_schur,Compression.block]
  simp only [contraction,Matrix.smul_mul]

theorem lastPort_partial {μ ν : YoungDiagram} {i j : ℕ}
    (hμ : μ.card = n) (hd : μ.colLen 0 ≤ Fintype.card T) (h : Adds μ ν (i,j)) :
    (Fintype.card T : ℂ) • ((lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) *
      lastPort T n * schur T n μ) =
      (upward (Fintype.card T) μ i : ℂ) • schur T n μ := by
  have he := (contraction T n).transition hμ hd h.up
  rw [grow_eq h.up,h.grow,contraction_eq,Matrix.smul_mul] at he
  refine he.trans ?_
  ext
  simp [Complex.real_smul, schur]

end QuantumSwitch.Young.Bell
