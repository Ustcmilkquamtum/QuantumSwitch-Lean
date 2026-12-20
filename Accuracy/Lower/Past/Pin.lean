import Accuracy.Lower.Past.Slice

/-!
# Pure comb amplitudes with private past coordinates held fixed
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Environment (lines_zero)

variable {k n : ℕ} {s : Fin n} {E : Type}

def splice (p : I s → E) (z : J s → E) (i : Fin n) : E :=
  if h : i ≤ s then p ⟨i,h⟩ else z ⟨i,lt_of_not_ge h⟩

def combine (s : Fin n) (E : Type) : (I s → E) × (J s → E) ≃ (Fin n → E) where
  toFun w := splice w.1 w.2
  invFun h := (fun i => h i,fun i => h i)
  left_inv w := by
    apply Prod.ext
    · funext i
      simp [splice,i.property]
    · funext i
      simp [splice,not_le_of_gt i.property]
  right_inv h := by
    funext i
    by_cases hi : i ≤ s <;> simp [splice,hi]

variable [NeZero k] (C : Protocol k n) (F : Operations k n) (ω : I s → Flag)

def pin (x : Head k s) : Operations k n := fun i e =>
  if h : i ≤ s then
    if e = choices k then F i (ω ⟨i,h⟩,x.2 ⟨i,h⟩) else 0
  else F i e

theorem pin_lines (x : Head k s) (z : J s → Emission k) (l : C.env) :
    lines C (pin F ω x) (splice (fun _ => choices k) z) l =
      lines C F (history ω x z) l := by
  unfold lines
  have : (fun i => pin F ω x i (splice (fun _ => choices k) z i)) =
      fun i => F i (history ω x z i) := by
    funext i
    by_cases hi : i ≤ s <;> simp [pin,splice,history,hi]
  rw [this]

theorem pin_zero (x : Head k s) (p : I s → Emission k)
    (hp : p ≠ fun _ => choices k) (z : J s → Emission k) (l : C.env) :
    lines C (pin F ω x) (splice p z) l = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact lines_zero _ i.val _ _ (by simp [pin,splice,i.property,hi])

theorem pin_gram (ω' : I s → Flag) (x y : Head k s) :
    gram C (pin F ω x) (pin F ω' y) =
      ∑ z : J s → Emission k, ∑ l, (lines C F (history ω x z) l)ᴴ *
        lines C F (history ω' y z) l := by
  rw [Frame.gram,← (combine s (Emission k)).sum_comp,Fintype.sum_prod_type,
    Finset.sum_eq_single (fun _ => choices k)]
  · simp only [combine,Equiv.coe_fn_mk,pin_lines]
  · intro p _ hp
    simp only [combine,Equiv.coe_fn_mk,pin_zero C F ω x p hp,Matrix.conjTranspose_zero,
      Matrix.zero_mul,Finset.sum_const_zero]
  · simp

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
