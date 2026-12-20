import Paper.Lower.Reverse.Coordinates
import Paper.Lower.Reverse.Sites
import QuantumSwitch.Channels.Words

/-!
# Matrix units on a chronological list of retained halves
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {n m : ℕ} {T G : Type}

def halves (e : Fin m ↪o Fin n) : Fin m ↪ Site n where
  toFun i := half (e i)
  inj' i j h := e.injective (by simpa [half] using h)

def init (e : Fin (m+1) ↪o Fin n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i : Fin m => e i.castSucc)
    (fun _ _ h => e.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h))

@[simp] theorem halves_apply (e : Fin m ↪o Fin n) (i : Fin m) : halves e i = half (e i) := rfl

@[simp] theorem init_apply (e : Fin (m+1) ↪o Fin n) (i : Fin m) :
    init e i = e i.castSucc := rfl

theorem halves_ne (e : Fin (m+1) ↪o Fin n) (i : Fin m) :
    halves (init e) i ≠ half (e (Fin.last m)) := by
  simp [half, i.castSucc_lt_last.ne]

theorem words_eq {a b : Words (m+1) T} :
    a = b ↔ a (Fin.last m) = b (Fin.last m) ∧ a ∘ Fin.castSucc = b ∘ Fin.castSucc := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    funext i
    refine Fin.lastCases h ?_ i
    exact fun j => congrFun h' j

theorem overwrite_init (e : Fin (m+1) ↪o Fin n) (x : Site n → T) (b : Words (m+1) T) :
    overwrite (halves (init e)) (update x (half (e (Fin.last m))) (b (Fin.last m)))
      (b ∘ Fin.castSucc) = overwrite (halves e) x b := by
  funext s
  by_cases h : ∃ i, halves e i = s
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in]
    refine Fin.lastCases ?_ ?_ i
    · rw [halves_apply, overwrite_out _ (halves_ne e), update_self]
    · intro j
      change overwrite (halves (init e)) _ _ (halves (init e) j) = b j.castSucc
      rw [overwrite_in, Function.comp_apply]
  · have ho := not_exists.mp h
    have h₁ : ∀ i, halves (init e) i ≠ s := fun i => ho i.castSucc
    have h₂ : s ≠ half (e (Fin.last m)) := Ne.symm (ho (Fin.last m))
    rw [overwrite_out _ h₁, overwrite_out _ ho, update_of_ne h₂]

variable [Fintype T] [DecidableEq T]

def unitOp (e : Fin m ↪o Fin n) (a b : Words m T) : Module.End ℂ (Wave n T G) :=
  (ports (halves e)).act (single a b 1)

theorem unitOp_apply (e : Fin m ↪o Fin n) (a b : Words m T)
    (v : Wave n T G) (x : Site n → T) (g : G) :
    unitOp e a b v (x,g) =
      if x ∘ halves e = a then v (overwrite (halves e) x b,g) else 0 := by
  rw [unitOp, Block.act_apply]
  by_cases h : x ∘ halves e = a
  · simp only [ports, h, Matrix.single_apply]
    simp
  · simp [ports, h, Ne.symm h]

theorem unitOp_zero (e : Fin 0 ↪o Fin n) (a b : Words 0 T) (v : Wave n T G) :
    unitOp e a b v = v := by
  funext ⟨x,g⟩
  rw [unitOp_apply, ite_eq_left (Subsingleton.elim _ _),
    show b = x ∘ halves e from Subsingleton.elim _ _, overwrite_self]

theorem unitOp_next (e : Fin (m+1) ↪o Fin n) (a b : Words (m+1) T) (v : Wave n T G) :
    unitOp e a b v =
      cell (half (e (Fin.last m))) (a (Fin.last m)) (b (Fin.last m))
        (unitOp (init e) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) v) := by
  funext ⟨x,g⟩
  rw [unitOp_apply, cell_apply, unitOp_apply, update_restrict _ (halves_ne e),
    overwrite_init]
  simp only [words_eq (m := m), ite_and]
  rfl

end

end QuantumSwitch.Paper.Lower.Reverse
