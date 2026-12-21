import Accuracy.Optimal.Precision.DirectedBell

/-! # Embedding blank record positions in a fixed list -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ} [NeZero k]

namespace Blank
open Shared

def coordinate (b : Bit) : Release k → Fin k
  | none => 0
  | some (_,x,y) => if b = 0 then x else y

def aside (b : Bit) : Release k → Option (Bit × Fin k)
  | none => none
  | some (c,x,y) => some (c,if b = 0 then y else x)

omit [NeZero k] in
theorem aside_none (b : Bit) (r : Release k) : aside b r = none ↔ r = none := by
  cases r <;> simp [aside]

theorem recover (b : Bit) {r s : Release k}
    (ha : aside b r = aside b s) (hx : coordinate b r = coordinate b s) : r = s := by
  rcases r with _|⟨c,x,y⟩ <;> rcases s with _|⟨e,u,v⟩ <;>
    by_cases h : b = 0 <;> simp_all [aside,coordinate]

theorem record (b : Bit) (y z : Fin k) (r s : Release k) :
    (Matrix.single y z (1:ℂ)) (coordinate b r) (coordinate b s) *
        (if aside b r = aside b s then 1 else 0) =
      EX b y z r s + (if r = s ∧ r = none ∧ y = 0 ∧ z = 0 then 1 else 0) := by
  rcases r with _|⟨c,x,i⟩ <;> rcases s with _|⟨e,u,j⟩ <;>
    by_cases h : b = 0 <;>
    simp [EX,groups,expose,aside,coordinate,h,columnUnit,unitEntry,Matrix.one_apply,
      Matrix.single_apply,ite_and,mul_ite,eq_comm]
  grind

def view (b : Bit) (u : Tape k q) := coordinate b ∘ u
def save (b : Bit) (u : Tape k q) := aside b ∘ u

theorem tape_recover (b : Bit) {u v : Tape k q}
    (ha : save b u = save b v) (hx : view b u = view b v) : u = v :=
  funext fun i => recover b (congrFun ha i) (congrFun hx i)

end Blank

end QuantumSwitch.Accuracy.Optimal.Precision
