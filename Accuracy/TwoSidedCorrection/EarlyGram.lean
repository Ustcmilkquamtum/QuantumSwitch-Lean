import Accuracy.TwoSidedCorrection.EarlyAction
import Accuracy.TwoSidedCorrection.GramReindex
import Accuracy.TwoSidedCorrection.IdealBridge

/-!
# The actual port embedding in the early-program calculation
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ} {ι β γ σ r : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] [DecidableEq r]

def portKet (ι γ : Type) [DecidableEq ι] [DecidableEq γ] (χ : Matrix σ r ℂ) :=
  (append (ι := ι) (α := γ) χ).submatrix (before ι γ σ r).symm id

theorem portKet_natural (χ : Matrix σ r ℂ) (v : Early n ι β → ℂ) :
    append χ * spectator ι (single γ v) =
      (single (ι × Extra γ σ r) v * portKet ι γ χ).submatrix (beforeEarly n ι β γ σ r) id := by
  rw [← withPorts_append, withPorts_single, portKet,
    ← Matrix.submatrix_mul_equiv _ _ _ (before ι γ σ r)]
  have h : ((append (ι := ι) (α := γ) χ).submatrix (before ι γ σ r).symm id).submatrix
      (before ι γ σ r) id = append χ := rfl
  rw [h]

omit [DecidableEq ι] [DecidableEq σ] in
theorem portAction_square (H : Blocks ι σ) :
    portAction β γ r H * portAction β γ r H = portAction β γ r (square H) := by
  rw [portAction, Matrix.submatrix_mul_equiv, correction_square]
  rfl

theorem portAction_second (H : Blocks ι σ) (χ : Matrix σ r ℂ) (V : Matrix (ι × β) ι ℂ) :
    let A := portAction β γ r H
    let K := portKet ι γ χ
    let W := V ⊗ₖ (1 : Matrix (Extra γ σ r) (Extra γ σ r) ℂ)
    Kᴴ * (Wᴴ * (A * A) * W) * K =
      (append χ)ᴴ * inputAction r (square H) (parallel γ V) * append χ := by
  intro A K W
  unfold A K
  rw [portAction_square, portKet, compression_reindex, inputAction_parallel]

theorem squarePrep_parallel (H : Blocks ι σ) (χ : Matrix σ r ℂ) (V : Matrix (ι × β) ι ℂ) :
    let A := portAction β γ r H
    let K := portKet ι γ χ
    let W := V ⊗ₖ (1 : Matrix (Extra γ σ r) (Extra γ σ r) ℂ)
    squarePrep (inputAction r H (parallel γ V)) (append χ) = squarePrep (Wᴴ * A * W) K := by
  intro A K W
  rw [inputAction_parallel]
  exact squarePrep_reindex (before ι γ σ r) (Wᴴ * A * W) K

set_option synthInstance.maxSize 512 in
theorem squarePrep_average (H : Blocks ι σ) (χ : Matrix σ r ℂ) (V : Matrix (ι × β) ι ℂ)
    (L : ℕ) :
    let A := portAction β γ r H
    let K := portKet ι γ χ
    let J := choi (Fin n) (Extra γ σ r) V
    let v := productVector (Fin n) (choiVector V)
    let G := spectator ι (single γ v)
    let Q := earlyCut ι (ι × β) (Extra γ σ r) n L
    Gᴴ * squarePrep (inputAction r H (earlyAverage n L ι β γ)) (append χ) * G =
      squarePrep (Q * raw (Fin n) ι A * Q) (J * K) := by
  intro A K J v G Q
  unfold G
  rw [squarePrep_right, portKet_natural, inputAction_average]
  exact squarePrep_reindex (beforeEarly n ι β γ σ r) (Q * raw (Fin n) ι A * Q) (J * K)

end

end QuantumSwitch.Accuracy.TwoSided.Program
