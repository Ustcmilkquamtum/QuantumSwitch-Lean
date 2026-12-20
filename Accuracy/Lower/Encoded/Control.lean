import Accuracy.Lower.Encoded.Reset
import Accuracy.Lower.Encoded.Orders

/-! # The control measurement on inputs outside the code -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open QuantumSwitch.Code (compress compress_apply compress_cp encode encode_apply outside
  outside_apply perp control_ext)
open scoped Kronecker

variable {T : Register} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def put (c : Bit) : ReferenceIsometry X (Bit × X) :=
  ReferenceIsometry.ofInjective (fun x => (c,x)) (fun _ _ h => (Prod.mk.inj h).2)

theorem put_entry (c b : Bit) (i j : X) :
    (put (X := X) c).matrix (b,i) j = if (b,i) = (c,j) then 1 else 0 := by
  simp [put,ReferenceIsometry.ofInjective]

theorem compress_put (c : Bit) (ρ : CMatrix (Bit × X)) :
    compress (put c) ρ = controlBlock ρ c c := by
  ext i j
  rw [compress_apply,Matrix.mul_apply,Finset.sum_eq_single (c,j)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single (c,i)]
    · simp [Matrix.conjTranspose_apply,put_entry]
    · rintro ⟨b,x⟩ _ h
      simp [Matrix.conjTranspose_apply,put_entry,h]
    · simp
  · rintro ⟨b,x⟩ _ h
    simp [put_entry,h]
  · simp

theorem encode_put (b c d : Bit) (ρ : CMatrix X) :
    controlBlock ((encode (put b)).map ρ) c d = if c = b ∧ d = b then ρ else 0 := by
  ext i j
  rw [controlBlock_apply,encode_apply]
  by_cases h : c = b <;> by_cases h' : d = b <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,put_entry,h,h',ite_mul,mul_ite,
      ← starRingEnd_apply]

def routes (a b : Register) : Option Bit → Register
  | none => a.controlled
  | some _ => b

def membership {a b : Register} (V : ReferenceIsometry a b) :
    Instrument b.controlled (routes a b) where
  op
    | none => compress (controlledIso V)
    | some c => (outside V).comp (compress (put c))
  cp := by
    rintro (_ | c)
    · exact compress_cp _
    · exact MatrixMap.isCompletelyPositive_comp _ _ (QuantumSwitch.Code.outside_cp _)
        (compress_cp _)
  total ρ := by
    rw [Fintype.sum_option,Fin.sum_univ_two]
    change (compress (controlledIso V) ρ).trace + ((outside V (compress (put 0) ρ)).trace +
      (outside V (compress (put 1) ρ)).trace) = ρ.trace
    rw [trace_control_blocks (compress _ ρ),compress_control,compress_control,compress_put,
      compress_put,trace_control_blocks ρ]
    rw [add_add_add_comm,QuantumSwitch.Code.total,QuantumSwitch.Code.total]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
