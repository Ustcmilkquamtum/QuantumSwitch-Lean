import Accuracy.Lower.Rare.Types

/-!
# The encoded channel and its activation effect
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open scoped Kronecker ComplexConjugate

variable {k : ℕ} {E : Type} [Fintype E]

def labelGate (P : Probability) (l : Bit) (u : Bool) : CMatrix Label :=
  Matrix.of fun y x => if flips (mark l u) x = y
    then (P.amplitude (enabled l x.1) u : ℂ) else 0

theorem gate_tensor (P : Probability) (l : Bit) (u : Bool) (M : CMatrix (Fin k)) :
    gate P l u M = labelGate P l u ⊗ₖ M := by
  ext y x
  simp [gate,labelGate,ite_mul]

theorem label_gram (P : Probability) (l : Bit) (u : Bool) (x y : Label) :
    ((labelGate P l u)ᴴ * labelGate P l u) x y =
      if x = y then ((P.amplitude (enabled l x.1) u ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (flips (mark l u) x)]
  · by_cases h : x = y
    · subst y
      simp [labelGate,sq]
    · simp [labelGate,h,(flips_injective (mark l u)).ne (Ne.symm h)]
  · intro z _ hz
    simp [labelGate,hz.symm]
  · simp

theorem label_sum (P : Probability) (l : Bit) :
    (labelGate P l false)ᴴ * labelGate P l false +
      (labelGate P l true)ᴴ * labelGate P l true = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.add_apply,label_gram,ite_true,← Complex.ofReal_add,
      P.amplitude_sum,Complex.ofReal_one, Matrix.one_apply_eq]
  · simp [label_gram,h]

namespace Branches

variable (A : Branches k E) (P : Probability) (l : Bit)

theorem effect (u : Bool) :
    (∑ e, if A.active e = u then (A.kraus P l e)ᴴ * A.kraus P l e else 0) =
      ((labelGate P l u)ᴴ * labelGate P l u) ⊗ₖ (1 : CMatrix (Fin k)) := by
  conv => rhs; rhs; rw [← A.iso u]
  ext x y
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : A.active e = u
  · rw [ite_eq_left h,ite_eq_left h,kraus,gate_tensor,h,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    rfl
  · simp [h]

theorem kraus_iso : ∑ e, (A.kraus P l e)ᴴ * A.kraus P l e = 1 := by
  have h := congrArg (fun M => M ⊗ₖ (1 : CMatrix (Fin k))) (label_sum P l)
  rw [Matrix.add_kronecker,Matrix.one_kronecker_one,← A.effect,← A.effect,
    ← Finset.sum_add_distrib] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  cases hh : A.active e <;> simp

def channel : Channel (Code k) (Code k) where
  map := MatrixMap.ofKraus (A.kraus P l)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using A.kraus_iso P l
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

end Branches
end QuantumSwitch.Accuracy.Lower.Rare
