import Accuracy.Lower.Rare.Interference
import Paper.Lower.Pattern.Slots

/-!
# A polynomial slot on the entire code

The data entry is a free complex variable in a clean slot. The label
gate, the attenuation, and every other physical outcome are constant.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT MvPolynomial
open QuantumSwitch.Haar (BiPoly BiHom bvalue)
open QuantumSwitch.Paper.Lower.Pattern (Slot Entry Mat tagged_hom tagged_diff
  tagged_value unitSlot)
open QuantumSwitch.Paper.Lower.Environment (embed)
open scoped Kronecker

abbrev Poly (k r : ℕ) := BiPoly (Fin k × Fin r) (Fin k)
abbrev PolySlot (k r : ℕ) := Mat (Fin k × Fin r) (Fin k) (Code k)
abbrev Variable (k r : ℕ) := Entry (Fin k) (Fin r)

variable {k n r : ℕ} (P : Probability) (N : Noise k r) (l : Bit)

def liftGate (M : CMatrix (Fin k)) : CMatrix (Code k) :=
  gate P l true ((N.η.a : ℂ) • M)

def liftSlot (M : Slot (Fin k) (Fin r)) : PolySlot k r :=
  Matrix.of fun y x => C (labelGate P l true y.1 x.1 * N.η.a) * M y.2 x.2

theorem lift_constant (M : CMatrix (Fin k)) :
    liftSlot P N l (M.map C) = (liftGate P N l M).map C := by
  ext y x
  simp [liftGate,liftSlot,gate_tensor,mul_assoc]

theorem lift_value (W V : Columns k r) (M : Slot (Fin k) (Fin r)) :
    (liftSlot P N l M).map (bvalue W V) = liftGate P N l (M.map (bvalue W V)) := by
  ext y x
  simp [liftGate,liftSlot,gate_tensor,mul_assoc]

theorem lift_hom {m j : ℕ} {M : Slot (Fin k) (Fin r)}
    (h : ∀ y x, BiHom m j (M y x)) (y x : Code k) :
    BiHom m j (liftSlot P N l M y x) := by
  unfold liftSlot
  rw [Matrix.of_apply]
  simpa using (BiHom.const (labelGate P l true y.1 x.1 * (N.η.a:ℂ))).mul (h y.2 x.2)

theorem lift_deriv (a : Variable k r ⊕ Variable k r) (M : Slot (Fin k) (Fin r)) :
    (liftSlot P N l M).map (pderiv a) = liftSlot P N l (M.map (pderiv a)) := by
  ext y x : 2
  simp [liftSlot]

theorem lift_zero : liftSlot P N l 0 = 0 := by
  ext y x : 2
  simp [liftSlot]

variable [NeZero k]

def entryGate (a : Variable k r) (e : Emission k) : CMatrix (Code k) :=
  liftGate P N l (unitSlot N.embedding a e)

def constantGate (e : Emission k) : CMatrix (Code k) :=
  gate P l (active k e) (N.operation 0 e)

def freeGate (e : Emission k) : PolySlot k r :=
  if e.1 = clean then
    liftSlot P N l (Paper.Lower.Pattern.tagged N.embedding (if l = 0 then Sum.inl else Sum.inr) e)
  else (constantGate P N l e).map C

theorem inactive_operation (W : Columns k r) (e : Emission k) (h : e.1 ≠ clean) :
    N.operation W e = N.operation 0 e := by
  rcases e with ⟨_|u,p⟩
  · rfl
  · cases u
    · exact (h rfl).elim
    · rfl

theorem active_operation (W : Columns k r) (e : Emission k) (h : e.1 = clean) :
    N.operation W e = (N.η.a:ℂ) • embed N.embedding (Haar.opBlock W) e := by
  by_cases he : e ∈ Set.range N.embedding
  · obtain ⟨i,rfl⟩ := he
    rw [N.clean_op,QuantumSwitch.Paper.Lower.Environment.embed_in]
  · rw [N.clean_off W h he,QuantumSwitch.Paper.Lower.Environment.embed_zero _ _
      (fun i hi => he ⟨i,hi.symm⟩),smul_zero]

theorem free_value (W V : Columns k r) (e : Emission k) :
    (freeGate P N l e).map (bvalue W V) =
      gate P l (active k e) (N.operation (if l = 0 then W else V) e) := by
  rw [freeGate]
  by_cases he : e.1 = clean
  · rw [ite_eq_left he,lift_value,active_operation N _ e he,
      show active k e = true by simp [active,he,clean]]
    by_cases hl : l = 0
    · rw [ite_eq_left hl,ite_eq_left hl,(tagged_value N.embedding W V _).1]
      rfl
    · rw [ite_eq_right hl,ite_eq_right hl,(tagged_value N.embedding W V _).2]
      rfl
  · rw [ite_eq_right he,inactive_operation N _ e he]
    ext x y
    simp [constantGate]

end QuantumSwitch.Accuracy.Lower.Rare
