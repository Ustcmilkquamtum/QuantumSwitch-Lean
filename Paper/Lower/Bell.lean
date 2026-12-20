import QuantumSwitch.Young.Bell.Window

/-!
# Supplementary Lemma S3.7

The number of ports is n+1. `arm_J` gives the identification of the
summand at r with the occupied wires, and `assembly_output` gives the
sum of the n+1 Bell projections. All bounds are in the Euclidean
operator norm or Löwner order.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

noncomputable section
namespace QuantumSwitch.Paper.Lower

open Young Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}

theorem output_sector (μ : YoungDiagram) :
    let P := (1 : CMatrix T) ⊗ₖ schur T (n+1) μ
    assembly T n * (assembly T n)ᴴ * P ≤
      (1 + ((μ.rowLen 0 : ℝ) - 1) / Fintype.card T) • P := by
  intro P
  let b := 1 + ((μ.rowLen 0 : ℝ) - 1) / Fintype.card T
  let p := fun ν => ν = μ
  have hb : 0 ≤ b := by
    have ht : 1 ≤ (Fintype.card T : ℝ) := by exact_mod_cast (Fintype.card_pos (α := T))
    unfold b
    have hs : -1 ≤ ((μ.rowLen 0 : ℝ) - 1) / Fintype.card T := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (μ.rowLen 0)]
    linarith
  have h : P = selection T (n+1) p :=
    (amplify_cut (wires_unitary T (n+1)) (onPorts_unitary T (n+1)) (fun _ => rfl) _).symm
  have hl := Γ_selection_le (T := T) (n := n) p b hb (by
    intro ν _ he
    rw [show ν = μ from he])
  rw [← h] at hl
  have hc : Commute P (Γ T (n+1)) := by rw [h]; exact selection_commutes p
  have hp : P * P = P := by rw [h];exact cut_square _ _
  have ha : Pᴴ = P := by rw [h];exact cut_adjoint _ _
  have hh := (Matrix.le_iff.mp hl).conjTranspose_mul_mul_same P
  rw [ha, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    hp,← Matrix.mul_assoc P (Γ T (n+1)),hc.eq,Matrix.mul_assoc, hp, Matrix.mul_assoc,hp] at hh
  rw [assembly_output]
  exact Matrix.le_iff.mpr hh

/-- S3.7 including the null space of the insertion map. -/
theorem bell_insertion (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (n k : ℕ) (ν μ : YoungDiagram) :
    let J := assembly T n
    let D := occupiedPart T n ν
    let P := (1 : CMatrix T) ⊗ₖ schur T (n+1) μ
    let d : ℝ := Fintype.card T
    Commute (Jᴴ * J) D ∧
    ((1 - (ν.colLen 0 : ℝ) / d) • D ≤ Jᴴ * J * D ∧
      Jᴴ * J * D ≤ (1 + (ν.rowLen 0 : ℝ) / d) • D) ∧
    ‖(Jᴴ * J - 1) * window T n k‖ ≤ (k : ℝ) / d ∧
    ‖J‖^2 ≤ 1 + (n : ℝ) / d ∧
    J * Jᴴ = Γ T (n+1) ∧
    J * Jᴴ * P ≤ (1 + ((μ.rowLen 0 : ℝ) - 1) / d) • P :=
  ⟨gram_reduces ν,gram_bounds ν,window_norm k,assembly_norm_sq,assembly_output,output_sector μ⟩

end QuantumSwitch.Paper.Lower
