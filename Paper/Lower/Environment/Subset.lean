import Paper.Lower.Environment.Lift

/-!
# A test on a sublist of the active coordinates
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n s k : ℕ} {R E Z : Type} {T X Y : Register}

def subwords (f : Fin k ↪o Fin s) : Block (Words s R) (Words k R) where
  get x := x ∘ f
  put x a := overwrite f.toEmbedding x a
  get_put _ _ := funext fun _ => overwrite_in _ _ _ _
  put_get x := overwrite_self f.toEmbedding x
  put_put _ _ _ := overwrite_last _ _ _ _

variable (f : Fin k ↪o Fin s)

theorem overwrite_sublist (e : Fin s ↪o Fin n) (ι : R ↪ E)
    (x : Words n E) (a : Words s R) (ha : x ∘ e = ι ∘ a) (d : Words k R) :
    overwrite e.toEmbedding x (ι ∘ overwrite f.toEmbedding a d) =
      overwrite (f.trans e).toEmbedding x (ι ∘ d) := by
  have hh (i : Fin s) (hi : ∀ j, f.toEmbedding j ≠ i) :
      ∀ j, (f.trans e).toEmbedding j ≠ e.toEmbedding i :=
    fun j h => hi j (e.injective h)
  funext u
  by_cases hu : ∃ i, e.toEmbedding i = u
  · obtain ⟨i,rfl⟩ := hu
    rw [overwrite_in, Function.comp_apply]
    by_cases hi : ∃ j, f.toEmbedding j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [overwrite_in]
      exact (overwrite_in (f.trans e).toEmbedding x (ι ∘ d) j).symm
    · rw [overwrite_out _ (not_exists.mp hi), overwrite_out _ (hh i (not_exists.mp hi))]
      exact (congrFun ha i).symm
  · have he : ∀ i, e.toEmbedding i ≠ u := not_exists.mp hu
    have hf : ∀ j, (f.trans e).toEmbedding j ≠ u := fun j => he (f j)
    rw [overwrite_out _ he, overwrite_out _ hf]

variable [Fintype R] [DecidableEq R]

def onChosen (M : CMatrix (Words k R)) : CMatrix (Words s R) :=
  LinearMap.toMatrix' ((subwords f).act M)

theorem onChosen_apply (M : CMatrix (Words k R)) (v : Words s R → ℂ) :
    onChosen f M *ᵥ v = (subwords f).act M v := by
  rw [onChosen, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

variable [Fintype E] [DecidableEq E] (c : Comb T X Y n)
  (ι : R ↪ E) (e : Fin s ↪o Fin n)

theorem lift_subset (M : CMatrix (Words k R)) (v : Space c E Z → ℂ) :
    lift c ι e (onChosen f M) v =
      lift c ι e 1 (lift c ι (f.trans e) M v) := by
  funext z
  by_cases h : ∃ a : Words s R, z.2.1 ∘ e = ι ∘ a
  · obtain ⟨a,ha⟩ := h
    rw [lift_of_record _ _ _ _ _ _ _ ha, lift_of_record _ _ _ _ _ _ _ ha]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have he : overwrite e.toEmbedding z.2.1 (ι ∘ a) = z.2.1 := by
      rw [← ha]
      exact overwrite_self _ _
    rw [he]
    let w := fun b : Words s R => v (z.1,overwrite e.toEmbedding z.2.1 (ι ∘ b),z.2.2)
    change (onChosen f M *ᵥ w) a = lift c ι (f.trans e) M v z
    have hh : z.2.1 ∘ (f.trans e) = ι ∘ (a ∘ f) := funext fun i => congrFun ha (f i)
    rw [onChosen_apply, Block.act_apply, lift_of_record _ _ _ _ _ _ _ hh]
    simp only [subwords, w, overwrite_sublist f e ι z.2.1 a ha]
  · rw [lift_zero _ _ _ _ _ _ (not_exists.mp h), lift_zero _ _ _ _ _ _ (not_exists.mp h)]

theorem subset_le [Fintype Z] [Nonempty E] (M : CMatrix (Words k R))
    (v : Space c E Z → ℂ) :
    weight (lift c ι e (onChosen f M) v) ≤ weight (lift c ι (f.trans e) M v) := by
  rw [lift_subset]
  exact (lift_projector c ι e (Matrix.conjTranspose_one) (one_mul 1)).bound _

end

end QuantumSwitch.Paper.Lower.Environment
