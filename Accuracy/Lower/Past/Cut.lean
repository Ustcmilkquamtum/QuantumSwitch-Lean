import Accuracy.Lower.Past.Trajectory

/-!
# Local purification for any two earlier emission histories
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} [NeZero k] (G : Experiment k r n) (C : Protocol k n)
  (b : Bit) (S : Mask) (s : Fin n)

def pastFlags (α : Fin n → Emission k) (i : I s) : Flag :=
  if i.val = s then replace else (α i.val).1

def pastData (α : Fin n → Emission k) (u : Fin k) : Head k s :=
  (u,fun i => (α i.val).2)

def f (α : Fin n → Emission k) (u y : Fin k) (t : Output C s) : ℂ :=
  trajectory C G.run.family b S (u,(fun i =>
    if h : s < i then t.1 ⟨i,h⟩ else if i = s then (replace,(α s).2.1,y) else α i),
    t.2.1,t.2.2)

theorem cut_eq (α : Fin n → Emission k) (u y : Fin k) :
    f G C b S s α u y = future C G.run.family b S (pastFlags s α)
      (setY (pastData s α u) y) := by
  funext t
  have he : history (pastFlags s α) (setY (pastData s α u) y) t.1 =
      fun i => if h : s < i then t.1 ⟨i,h⟩ else if i = s then (replace,(α s).2.1,y) else α i := by
    funext i
    by_cases h : i = s
    · subst i
      rw [history_at]
      simp [setY,pastData,pastFlags,endAt]
    rw [history_setY _ _ _ _ h]
    by_cases hi : i ≤ s
    · simp [history,hi,not_lt_of_ge hi,pastData,pastFlags,h]
    · simp [history,hi,lt_of_not_ge hi]
  rw [future,he]
  rfl

theorem local_purification (α β : Fin n → Emission k) (u v y y' : Fin k) :
    overlap (f G C b S s α u y) (f G C b S s β v y') =
      if y = y' then overlap (f G C b S s α u 0) (f G C b S s β v 0) else 0 := by
  rw [cut_eq,cut_eq,cut_eq,cut_eq]
  exact future_overlap C b S (pastFlags s α) (pastFlags s β) G
    (by simp [pastFlags,endAt]) (by simp [pastFlags,endAt]) _ _ _ _

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
