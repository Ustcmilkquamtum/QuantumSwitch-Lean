import Accuracy.Allocation.Physical.Gram
import Accuracy.Allocation.Physical.Ensemble

/-!
# Trace-preserving continuations after the selected call

The marked effect vanishes only after summing all continuations.
No individual history is required to preserve trace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix Score QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T X Y R D : Register}

abbrev Suffix (I : Type) (X Y : Register) := Ensemble (Tape I X Y)

def siteMark (Z : CMatrix (Pair I)) (α β : Pair I) :=
  (L Z)⁻¹ * unit 0 1 α β * (L Z)⁻¹

namespace Suffix

def process (F : Suffix I X Y) (Z : CMatrix (Pair I)) (s t : ℝ) (ρ : CMatrix X) :=
  F.total fun P => P.value (L Z) s t ρ

def totalGram (F : Suffix I X Y) (Z : CMatrix (Pair I)) :=
  F.total fun P => P.gram (L Z)

def marked (F : Suffix I X Y) (Z : CMatrix (Pair I)) (α β : Pair I) :=
  F.total fun P => P.loss (L Z) (siteMark Z α β)

structure Sound (F : Suffix I X Y) : Prop where
  preserved : ∀ Z, ‖Z‖ ≤ 1/2 → totalGram F Z = 1
  cancelled : ∀ Z, ‖Z‖ ≤ 1/2 → ∀ α β, marked F Z α β = 0

def place (F : Suffix I D Y) (K : Matrix D X ℂ) (n : ℕ) : Suffix I X Y :=
  F.map fun P => P.pre K n

theorem process_place (F : Suffix I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (Z : CMatrix (Pair I)) (s t : ℝ) (ρ : CMatrix X) :
    process (place F K n) Z s t ρ =
      process F Z s t (((s:ℂ)^n • K) * ρ * ((s:ℂ)^n • K)ᴴ) := by
  simp only [process,place,Ensemble.total_map,Tape.value_pre]

theorem gram_place (F : Suffix I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (Z : CMatrix (Pair I)) :
    totalGram (place F K n) Z = Kᴴ * totalGram F Z * K := by
  simp only [totalGram,place,Ensemble.total_map]
  simp only [Tape.gram_pre,Ensemble.total,
    Matrix.mul_sum,Matrix.sum_mul]

theorem marked_place (F : Suffix I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (Z : CMatrix (Pair I)) (α β : Pair I) :
    marked (place F K n) Z α β = Kᴴ * marked F Z α β * K := by
  simp only [marked,place,Ensemble.total_map]
  simp only [Tape.loss_pre,Ensemble.total,
    Matrix.mul_sum,Matrix.sum_mul]

def erasing (F : Suffix I (T.tensor R) Y) (C : Layout I T) (p : ℝ) :
    Suffix I (T.tensor R) Y := F.map fun P => P.burst C p

theorem process_erasing (F : Suffix I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (Z : CMatrix (Pair I)) (s t : ℝ) (ρ : CMatrix (T × R)) :
    process (erasing F C p) Z s t ρ = ∑ a : Letter I, process F Z s t
        ((((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R)) * ρ *
        (((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R))ᴴ) := by
  simp only [process,erasing,Ensemble.total_map]
  simp only [Tape.value_burst,Ensemble.total]
  rw [Finset.sum_comm]
  rfl

theorem gram_erasing (F : Suffix I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (Z : CMatrix (Pair I)) :
    totalGram (erasing F C p) Z = sandwich (Y := T.tensor R) (X := T.tensor R)
      (Tape.headOp R C p (L Z)) 1 (totalGram F Z) := by
  simp only [totalGram,erasing,Ensemble.total_map]
  simp only [Tape.gram_burst,Ensemble.total,
    sandwich_sum (X := T.tensor R) (Y := T.tensor R)]

theorem marked_erasing (F : Suffix I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (Z : CMatrix (Pair I)) (α β : Pair I) :
    marked (erasing F C p) Z α β =
      sandwich (Y := T.tensor R) (X := T.tensor R) (Tape.headOp R C p (L Z))
        (siteMark Z α β) (totalGram F Z) +
      sandwich (Y := T.tensor R) (X := T.tensor R) (Tape.headOp R C p (L Z))
        1 (marked F Z α β) := by
  simp only [marked,totalGram,erasing,Ensemble.total_map]
  simp only [Tape.loss_burst,Ensemble.total,
    sandwich_sum (X := T.tensor R) (Y := T.tensor R),Finset.sum_add_distrib]

end Suffix
end QuantumSwitch.Accuracy.Allocation.Physical
