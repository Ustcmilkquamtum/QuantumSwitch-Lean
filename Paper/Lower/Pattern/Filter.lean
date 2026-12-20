import Paper.Lower.Pattern.Insert
import Paper.Lower.Coherent.Bound

/-!
# Bell bras commute with projections on the remaining private records
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open Coherent (filterLog)

variable {n s : ℕ} {T X L : Register} (c : Comb T X (L.tensor T) n)
  (l : L) (d : T × T) {p t : Fin n}

theorem bras_le [Nonempty T] (hpt : p ≠ t) (v : History c) :
    weight (bras c l d p t v) ≤ weight v := by
  rw [bras_weight c l d hpt]
  refine (control_weight _ _ _).trans ?_
  rw [test_weight]
  exact ((Q_proj p t).bound _).trans (((R_proj t).bound _).trans
    (((P_proj p).bound _).trans_eq (pack_weight c v)))

theorem bras_sub (p t : Fin n) (v w : History c) :
    bras c l d p t (v - w) = bras c l d p t v - bras c l d p t w := by
  funext z
  simp only [Pi.sub_apply,bras,slotState,Finset.sum_sub_distrib,mul_sub]
  split <;> simp

theorem sum_three {A D : Type} [Fintype A] [Fintype D] (f : A → A → A → D → ℂ) :
    (∑ a, ∑ b, ∑ u, ∑ w, f a b u w) = ∑ w, ∑ a, ∑ b, ∑ u, f a b u w := by
  have hh := Finset.sum_comm (s := Finset.univ (α := A × A × A))
    (t := Finset.univ (α := D)) (f := fun x w => f x.1 x.2.1 x.2.2 w)
  simpa only [Fintype.sum_prod_type] using hh

variable (e : Fin s ↪o Fin n)
  (hp : ∀ i, e i ≠ p) (ht : ∀ i, e i ≠ t)

include hp ht in
theorem slot_act (M : CMatrix (Words s (T × T))) (v : History c)
    (h : Fin n → T × T) (k : c.env) (a b u : T) :
    slotState c l p t ((records c e).act M v) h k a b u =
      ∑ x, M (h ∘ e) x * slotState c l p t v (overwrite e.toEmbedding h x) k a b u := by
  have hz : pair p t h (a,u) (u,b) ∘ e = h ∘ e :=
    funext fun i => pair_other (hp i) (ht i) _ _ _
  simp only [slotState,Block.act_apply,records,hz]
  simp only [pair, overwrite_update _ hp,
    overwrite_update _ ht]

include hp ht in
theorem bras_act (M : CMatrix (Words s (T × T))) (v : History c) :
    bras c l d p t ((records c e).act M v) =
      (ports e.toEmbedding).act M (bras c l d p t v) := by
  funext ⟨h,k⟩
  have he (x : Words s (T × T)) : overwrite e.toEmbedding h x p = h p :=
    overwrite_out _ hp _ _
  have hf (x : Words s (T × T)) : overwrite e.toEmbedding h x t = h t :=
    overwrite_out _ ht _ _
  simp only [bras,Block.act_apply,ports, he,hf, slot_act c l e hp ht]
  split
  · simp only [sum_three,← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp

include hp ht in
theorem bras_filter {R : Type} [Fintype R] [DecidableEq R] (ι : R ↪ T × T) (k : ℕ)
    (v : History c) :
    filterLog ι e k (bras c l d p t v) =
      bras c l d p t (lift c ι e (window R s k) v) :=
  (bras_act c l d e hp ht _ _).symm

end

end QuantumSwitch.Paper.Lower.Pattern
