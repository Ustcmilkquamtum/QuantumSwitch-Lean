import Paper.Lower.Environment.Lift

/-!
# Operations on disjoint private records commute
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n s m : ℕ} {T X Y : Register} {E R D Z : Type}
  (c : Comb T X Y n) (e : Fin s ↪o Fin n) (f : Fin m ↪o Fin n)

theorem disjoint_get (hd : ∀ i j, e i ≠ f j) (x : Fin n → E) (a : Words s E) :
    overwrite e.toEmbedding x a ∘ f = x ∘ f := by
  funext j
  exact overwrite_out _ (fun i => hd i j) _ _

theorem disjoint_put (hd : ∀ i j, e i ≠ f j)
    (x : Fin n → E) (a : Words s E) (b : Words m E) :
    overwrite f.toEmbedding (overwrite e.toEmbedding x a) b =
      overwrite e.toEmbedding (overwrite f.toEmbedding x b) a := by
  funext p
  by_cases h : ∃ i, e.toEmbedding i = p
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_out _ (show ∀ j, f.toEmbedding j ≠ e.toEmbedding i from
      fun j => (hd i j).symm), overwrite_in, overwrite_in]
  · rw [overwrite_out _ (not_exists.mp h)]
    unfold overwrite
    split <;> simp

variable [Fintype E] [Fintype R] [Fintype D]

theorem records_comm (hd : ∀ i j, e i ≠ f j)
    (M : CMatrix (Words s E)) (N : CMatrix (Words m E)) (v : Space c E Z → ℂ) :
    (records c e).act M ((records c f).act N v) = (records c f).act N ((records c e).act M v) := by
  funext z
  have hd' : ∀ j i, f j ≠ e i := fun j i => (hd i j).symm
  simp only [Block.act_apply, records, Finset.mul_sum, disjoint_get e f hd, disjoint_get f e hd',
    disjoint_put e f hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem lift_comm [DecidableEq E] (hd : ∀ i j, e i ≠ f j) (ι : R ↪ E) (κ : D ↪ E)
    (M : CMatrix (Words s R)) (N : CMatrix (Words m D)) (v : Space c E Z → ℂ) :
    lift c ι e M (lift c κ f N v) = lift c κ f N (lift c ι e M v) :=
  records_comm c e f hd _ _ _

end

end QuantumSwitch.Paper.Lower.Environment
