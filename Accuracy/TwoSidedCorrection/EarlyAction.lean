import Accuracy.TwoSidedCorrection.EarlyWires

/-!
# The Bell contraction with all sender and receiver wires

The raw mean, the cutoff and the input correction are shown equal to
their target-first forms by explicit permutations of basis coordinates.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ} {ι β γ σ r : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] [DecidableEq r]

omit [Fintype β] [Fintype γ] [Fintype σ] [Fintype r] in
theorem withPorts_C :
    withPorts σ r ((C n ι (ι × β) γ).submatrix (earlyOutput n ι β γ) (earlyInput n ι β γ)) =
      (C n ι (ι × β) (Extra γ σ r)).submatrix
        (afterEarly n ι β γ σ r) (beforeEarly n ι β γ σ r) := by
  ext ⟨⟨i,⟨b,a,u⟩,s⟩,x⟩ ⟨⟨j,⟨c,v⟩,t⟩,y⟩
  by_cases hs : s = t <;> by_cases hx : x = y <;>
    simp [withPorts, liftU, block, earlyOutput, earlyInput, afterEarly, beforeEarly, C, average,
      stack, bell, Matrix.one_apply, hs, hx]

omit [Fintype β] [Fintype γ] [Fintype σ] [Fintype r] in
theorem withPorts_earlyCut (L : ℕ) :
    withPorts σ r ((earlyCut ι (ι × β) γ n L).submatrix (earlyInput n ι β γ)
      (earlyInput n ι β γ)) =
      (earlyCut ι (ι × β) (Extra γ σ r) n L).submatrix
        (beforeEarly n ι β γ σ r) (beforeEarly n ι β γ σ r) := by
  ext ⟨⟨i,⟨a,u⟩,s⟩,x⟩ ⟨⟨j,⟨c,v⟩,t⟩,y⟩
  by_cases hs : s = t <;> by_cases hx : x = y <;>
    simp [withPorts, liftU, block, earlyInput, beforeEarly, earlyCut, liftCut, separate,
      Matrix.one_apply, hs, hx]

theorem withPorts_average (L : ℕ) :
    withPorts σ r (earlyAverage n L ι β γ) =
      (C n ι (ι × β) (Extra γ σ r) * earlyCut ι (ι × β) (Extra γ σ r) n L).submatrix
        (afterEarly n ι β γ σ r) (beforeEarly n ι β γ σ r) := by
  rw [earlyAverage, ← Matrix.submatrix_mul_equiv _ _ _ (earlyInput n ι β γ), ← withPorts_mul,
    withPorts_C, withPorts_earlyCut, Matrix.submatrix_mul_equiv]

theorem inputAction_average (H : Blocks ι σ) (L : ℕ) :
    let e := beforeEarly n ι β γ σ r
    let A := portAction β γ r H
    let Q := earlyCut ι (ι × β) (Extra γ σ r) n L
    inputAction r H (earlyAverage n L ι β γ) =
      (Q * raw (Fin n) ι A * Q).submatrix e e := by
  intro e A Q
  rw [inputAction, withPorts_average, portAction_early H, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, conjTranspose_mul,
    earlyCut_adjoint, ← C_compression]
  simp only [e, A, Q, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem inputAction_parallel (H : Blocks ι σ) (V : Matrix (ι × β) ι ℂ) :
    let e := before ι γ σ r
    let A := portAction β γ r H
    let W := V ⊗ₖ (1 : Matrix (Extra γ σ r) (Extra γ σ r) ℂ)
    inputAction r H (parallel γ V) = (Wᴴ * A * W).submatrix e e := by
  rw [inputAction, withPorts_parallel, portAction_eq H, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem inputAction_compressed (H : Blocks ι σ) (V : Matrix (ι × β) ι ℂ) (L : ℕ) :
    let e := before ι γ σ r
    let A := portAction β γ r H
    let Q := earlyCut ι (ι × β) (Extra γ σ r) n L
    let v := productVector (Fin n) (choiVector V)
    let J := choi (Fin n) (Extra γ σ r) V
    let G := withPorts σ r (spectator ι (single γ v))
    Gᴴ * inputAction r H (earlyAverage n L ι β γ) * G =
      (Jᴴ * (Q * raw (Fin n) ι A * Q) * J).submatrix e e := by
  intro e A Q v J G
  unfold G
  rw [withPorts_single, inputAction_average, conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Program
