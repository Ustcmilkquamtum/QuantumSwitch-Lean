import Paper.Lower.Environment.Contraction
import Paper.Lower.Environment.Touch
import Paper.Lower.Reverse.Units

/-!
# Chronological update of a rectangular environment test
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n m : ℕ} {R E W Z : Type} {T X Y : Register}

def splitWord (R : Type) (m : ℕ) : Words (m+1) R ≃ R × Words m R where
  toFun a := (a (Fin.last m),a ∘ Fin.castSucc)
  invFun x := Fin.lastCases x.1 x.2
  left_inv a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv x := by
    apply Prod.ext
    · simp
    · funext i; simp

theorem split_sum [Fintype R] (f : R → Words m R → ℂ) :
    ∑ a : Words (m+1) R, f (a (Fin.last m)) (a ∘ Fin.castSucc) =
      ∑ i, ∑ x, f i x := by
  rw [← Fintype.sum_prod_type' f]
  exact Equiv.sum_comp (splitWord R m) (fun x => f x.1 x.2)

variable (e : Fin (m+1) ↪o Fin n)

theorem earlier (i : Fin m) : (init e).toEmbedding i ≠ e (Fin.last m) :=
  (e.strictMono i.castSucc_lt_last).ne

theorem untouched (x : Fin n → E) (d : E) :
    update x (e (Fin.last m)) d ∘ (init e) = x ∘ init e :=
  update_restrict (init e).toEmbedding (earlier e) x d

theorem overwrite_next (x : Fin n → E) (a : Words (m+1) E) :
    overwrite e.toEmbedding x a =
      overwrite (init e).toEmbedding (update x (e (Fin.last m)) (a (Fin.last m)))
       (a ∘ Fin.castSucc) := by
  funext p
  by_cases h : ∃ i, e.toEmbedding i = p
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in]
    refine Fin.lastCases ?_ ?_ i
    · change a (Fin.last m) = overwrite (init e).toEmbedding _ _ (e (Fin.last m))
      rw [overwrite_out _ (earlier e), update_self]
    · intro j
      exact (overwrite_in (init e).toEmbedding _ (a ∘ Fin.castSucc) j).symm
  · have ho : ∀ i, e.toEmbedding i ≠ p := not_exists.mp h
    have he : ∀ i, (init e).toEmbedding i ≠ p := fun i => ho i.castSucc
    rw [overwrite_out _ ho, overwrite_out _ he, update_of_ne
      (show p ≠ e (Fin.last m) from (ho (Fin.last m)).symm)]

variable [Fintype W] (F : Matrix W (Words m R) ℂ) (D : R → CMatrix W)

def appendStep : Matrix W (Words (m+1) R) ℂ :=
  of fun w a => ∑ u, D (a (Fin.last m)) w u * F u (a ∘ Fin.castSucc)

variable [Fintype R] [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
  (c : Comb T X Y n) (ι : R ↪ E) (d : E)

theorem touch_read (p : Fin n) (v : Space c E (Z × W) → ℂ)
    (z : Z) (w : W) (x : Fin n → E) (y : c.env × Y) :
    touch c p (readStep ι d D) v ((z,w),x,y) =
      if x p = d then ∑ u, ∑ i, D i w u * v ((z,u),update x p (ι i),y) else 0 := by
  rw [touch_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases h : x p = d
  · simp [readStep,h]
    refine Finset.sum_congr rfl fun u _ => ?_
    symm
    refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
    · intro i hi
      rw [embed_zero ι D (fun j h' => hi ⟨j,h'.symm⟩)]
      simp
    · intro i
      rw [embed_in]
  · simp [readStep,h]

theorem contract_next (v : Space c E Z → ℂ) :
    contract c ι e d (appendStep F D) v =
      touch c (e (Fin.last m)) (readStep ι d D) (contract c ι (init e) d F v) := by
  funext ⟨⟨z,w⟩,x,y⟩
  rw [touch_read, contract_apply]
  have hx : (x ∘ e = fun _ => d) ↔ x (e (Fin.last m)) = d ∧ (x ∘ init e = fun _ => d) :=
    words_eq
  simp only [hx, ite_and, contract_apply, untouched]
  split
  · split
    · simp only [appendStep, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc,
        overwrite_next]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact split_sum (fun i a => D i w u * (F u a *
        v (z,overwrite (init e).toEmbedding (update x (e (Fin.last m)) (ι i)) (ι ∘ a),y)))
    · simp
  · rfl

end

end QuantumSwitch.Paper.Lower.Environment
