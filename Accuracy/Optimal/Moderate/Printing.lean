import Accuracy.Optimal.Moderate.Sheets
import Accuracy.Optimal.Moderate.TerminalFactors

/-! # Realizing a partially marked history as a physical vector -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

abbrev Print (k n : ℕ) (G : Type) := Sheet n (Ink k) G

def printedFactors (D : Fin n → Geometry k) (z : Tape k n) (t : Fin n) :=
  (z t).elim (exposeRaw (D t)) (fun e => overwriteMark e * exposeRaw (D t))

def printMap (D : Fin n → Geometry k) (z : Tape k n) :
    Sheet n (Private k) G →ₗ[ℂ] Print k n G := fibres (printedFactors D z)

theorem print_empty (D : Fin n → Geometry k) (v : Sheet n (Private k) G) :
    printMap D (emptyTape k n) v =
      fibres (fun t => labelled (D t)) (fibres (fun t => (D t).liftMatrix) v) := by
  rw [fibres_mul]
  rfl

theorem write_print (D : Fin n → Geometry k) (z : Tape k n) (t : Fin n)
    (e : Stamp k) (v : Sheet n (Private k) G) :
    writeSite t (overwriteMark e) (printMap D z v) =
      if z t = none then printMap D (update z t (some e)) v else 0 := by
  rw [printMap,writeSite_fibres]
  split
  next h =>
    rw [printMap]
    congr 2
    funext s
    by_cases hs : s = t
    · subst s
      simp [printedFactors,h]
    · simp [printedFactors,hs]
  next h =>
    apply fibres_zero (s := t)
    rw [update_self]
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
    simp [printedFactors,ha,← Matrix.mul_assoc,overwrite_cancel]

theorem print_pair [Fintype G] (D : Fin n → Geometry k) (z : Tape k n)
    (u v : Sheet n (Private k) G) :
    overlap (printMap D (emptyTape k n) u) (printMap D z v) =
      overlap u (fibres (traceFactors (fun t => (D t).Z) z) v) := by
  rw [printMap,printMap,fibres_adjoint,fibres_mul]
  congr 3
  funext t
  simp only [printedFactors,traceFactors,emptyTape,Option.elim_none]
  cases (z t) <;> simp [exposeRaw_pair,overwrite_pull]

abbrev Ancilla (C : Protocol k n) := C.env × Bit × Fin 3 × Bit

theorem pin_act (i j : Fin k) (M : PrivateFactors k n) (u : State C) :
    pin i j (act C M u) = fibres (G := Ancilla C) M (pin i j u) := rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
