import Accuracy.Allocation.Physical.Suffix

/-!
# Exact cancellation at the first query of a continuation
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T R Y : Register}
  {C : Layout I T} {p : ℝ}

namespace Suffix

omit [Nonempty I] in
theorem head_cancels (R : Register) (C : Layout I T) (p : ℝ)
    {Z : CMatrix (Pair I)} (hz : ‖Z‖ ≤ 1/2) (α β : Pair I) :
    sandwich (Y := T.tensor R) (X := T.tensor R) (Tape.headOp R C p (L Z))
      (siteMark Z α β) 1 = 0 := by
  have h := congrArg (fun V : CMatrix T => V ⊗ₖ (1 : CMatrix R)) (marked_effect C p hz α β)
  change (∑ x, ∑ y, siteMark Z α β x y • ((erased C p Z x)ᴴ * erased C p Z y)) ⊗ₖ
    (1 : CMatrix R) = (0 : CMatrix T) ⊗ₖ (1 : CMatrix R) at h
  simp only [Tape.kr_sum (T := T) (R := R),Matrix.smul_kronecker,
    Matrix.zero_kronecker,erased] at h
  simp only [sandwich,Tape.headOp,Matrix.mul_one,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul]
  exact h

def addCall (F : Suffix I (T.tensor R) Y) (C : Layout I T) (p : ℝ) :=
  Ensemble.both (place F (idle C p ⊗ₖ (1 : CMatrix R)) 1) (erasing F C p)

omit [Nonempty I] in
theorem marked_both {X : Register} (F G : Suffix I X Y) (Z : CMatrix (Pair I)) (α β : Pair I) :
    marked (Ensemble.both F G) Z α β = marked F Z α β + marked G Z α β :=
  Ensemble.total_both F G _

omit [Nonempty I] in
theorem process_both {X : Register} (F G : Suffix I X Y) (Z : CMatrix (Pair I)) (s t : ℝ)
    (ρ : CMatrix X) :
    process (Ensemble.both F G) Z s t ρ = process F Z s t ρ + process G Z s t ρ :=
  Ensemble.total_both F G _

omit [Nonempty I] in
theorem marked_addCall (F : Suffix I (T.tensor R) Y) (hs : Sound F)
    (C : Layout I T) (p : ℝ) {Z : CMatrix (Pair I)} (hz : ‖Z‖ ≤ 1/2) (α β : Pair I) :
    marked (addCall F C p) Z α β = 0 := by
  rw [addCall,marked_both]
  rw [marked_place,marked_erasing,hs.preserved Z hz,hs.cancelled Z hz,
    sandwich_zero,head_cancels _ _ _ hz]
  simp

omit [Nonempty I] [DecidableEq I] in
theorem length_addCall (F : Suffix I (T.tensor R) Y) {n : ℕ}
    (h : F.Each fun P => P.len = n) (C : Layout I T) (p : ℝ) :
    (addCall F C p).Each fun P => P.len = n+1 := by
  rw [addCall,Ensemble.each_both,place,erasing,Ensemble.each_map,Ensemble.each_map]
  constructor
  · intro i
    have hi := h i
    simp only [Tape.len] at *
    omega
  · intro i
    have hi := h i
    simp only [Tape.len] at *
    omega

end Suffix
end QuantumSwitch.Accuracy.Allocation.Physical
