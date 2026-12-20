import QuantumSwitch.Channels.ManySwitch
import QuantumSwitch.Channels.Switch
import Mathlib.Data.List.FinRange

/-! # The two designated orders of the complete multi-channel switch -/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Orders

/-- The first two labels and n further labels, for a total of n+2. -/
abbrev Label (n : ℕ) := Option (Option (Fin n))
abbrev Control (n : ℕ) := Equiv.Perm (Label n)
abbrev first (n : ℕ) : Label n := none
abbrev second (n : ℕ) : Label n := some none
abbrev other {n : ℕ} (i : Fin n) : Label n := some (some i)

variable {n : ℕ}

theorem label_count (n : ℕ) : Fintype.card (Label n) = n + 2 := by simp [Label]

/-- The enumeration is written in reverse chronological order. -/
def labels (n : ℕ) : QuantumSwitch.Orders.Enumeration (Label n) where
  order := (List.ofFn (@other n)).reverse ++ [second n, first n]
  nodup := by
    rw [← List.nodup_reverse, List.reverse_append]
    simp [first, second, other, List.mem_ofFn, List.nodup_ofFn, Function.Injective]
  all := by
    rintro (_|(_|k))
    · simp [first]
    · simp [second]
    · simp [List.mem_ofFn, other]

def orderPair (n : ℕ) (c : Fin 2) : Control n :=
  if c = 0 then Equiv.refl _ else Equiv.swap (first n) (second n)

theorem orderPair_injective (n : ℕ) : Function.Injective (orderPair n) := by
  have h : orderPair n 0 ≠ orderPair n 1 := by
    intro he
    have q := DFunLike.congr_fun he (first n)
    simp [orderPair, first, second] at q
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h,h.symm]

def pair {T : Type} [Fintype T] [DecidableEq T] (U V : CMatrix T) :
    Label n → CMatrix T
  | none => U
  | some none => V
  | some (some _) => 1

open QuantumSwitch.Orders

variable {T : Type} [Fintype T] [DecidableEq T] (U V : CMatrix T)

private theorem sequence_rest (l : List (Label n)) (h : ∀ i ∈ l, ∃ j, i = other j) :
    QuantumSwitch.Orders.sequence (pair U V) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j,rfl⟩ := h i List.mem_cons_self
    rw [QuantumSwitch.Orders.sequence, ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp [pair]

theorem selected_product (n : ℕ) (c : Fin 2) :
    QuantumSwitch.Orders.sequence (pair U V) ((labels n).order.map (orderPair n c)) = orderedOp U V c := by
  change QuantumSwitch.Orders.sequence (pair U V)
    (((List.ofFn (@other n)).reverse ++ [second n, first n]).map (orderPair n c)) = _
  rw [List.map_append, sequence_append, sequence_rest U V _ ?_, Matrix.one_mul]
  · by_cases h : c = 0 <;> simp [orderPair, orderedOp, h, QuantumSwitch.Orders.sequence, first, second, pair]
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    rw [List.mem_reverse, List.mem_ofFn] at hk
    obtain ⟨j,rfl⟩ := hk
    refine ⟨j, ?_⟩
    by_cases h : c = 0 <;> simp [orderPair, h, Equiv.swap_apply_def, other, first, second]

end QuantumSwitch.Paper.Orders
