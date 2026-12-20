import Paper.Lower.Environment.Lift
import Accuracy.Lower.Frame.Marked

/-!
# Retained records are supported on the active Kraus coordinates
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n s : ℕ} {T X Y : Register} {E R Z : Type} {c : Comb T X Y n}
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq Z]
  {b : Base T E n} {ι : R ↪ E} {A : R → CMatrix T}
  {e : Fin s ↪o Fin n} {v : Space c E Z → ℂ}

def Supported (c : Comb T X Y n) (ι : R ↪ E) (e : Fin s ↪o Fin n)
    (v : Space c E Z → ℂ) : Prop :=
  ∀ z, v z ≠ 0 → ∃ a : Words s R, z.2.1 ∘ e = ι ∘ a

omit [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq Z] in
theorem lines_zero (F : Family T E n) (j : Fin n) (h : Fin n → E) (k : c.env)
    (he : F j (h j) = 0) : lines c F h k = 0 := by
  let U i := F i (h i)
  have hh : update U j 0 = U := by rw [← he]; exact update_eq_self _ _
  change c.amp U k = _
  have hm : c.amp (update U j 0) k = 0 := map_zero (slotMap c U j k)
  rwa [hh] at hm

theorem supported (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) : Supported c ι e v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨F,hF,z,x,rfl⟩ := hv
    intro w hw
    have hh (i : Fin s) : ∃ r, w.2.1 (e i) = ι r := by
      by_contra! hn
      have hz : F (e i) (w.2.1 (e i)) = 0 := by
        rw [hF _ (Nat.zero_le _), he i, embed_zero ι A hn]
      apply hw
      simp [atom, lines_zero (c := c) F (e i) w.2.1 w.2.2.1 hz]
    choose a ha using hh
    exact ⟨a,funext ha⟩
  | zero => exact fun z hz => False.elim (hz rfl)
  | add x y _ _ hx hy =>
    intro z hz
    by_cases h : x z = 0
    · exact hy z (by simpa [h] using hz)
    · exact hx z h
  | smul a x _ hx =>
    intro z hz
    exact hx z (fun he => hz (by simp [he]))

theorem supported_one [DecidableEq R] (he : ∀ i, b.family (e i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) : lift c ι e 1 v = v :=
  lift_one c ι e v (supported he hv)

end

end QuantumSwitch.Paper.Lower.Environment
