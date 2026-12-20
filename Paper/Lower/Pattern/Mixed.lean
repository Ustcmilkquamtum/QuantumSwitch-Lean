import Paper.Lower.Pattern.Slots

/-!
# A mixed derivative is the sum of all pairs of matrix-unit insertions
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

open MvPolynomial

variable {T X Y : Register} {R E : Type} {n : ℕ}

def inserted (G : Family T E n) (p t : Fin n) (M N : E → CMatrix T) :=
  update (update G t N) p M

theorem inserted_swap (G : Family T E n) {p t : Fin n} (h : p ≠ t) (M N : E → CMatrix T) :
    inserted G p t M N = inserted G t p N M := update_comm h.symm _ _ _

variable [Fintype R] [DecidableEq E] (c : Comb T X Y n)
  (ι : R ↪ E) (A B : Finset (Fin n)) (G : Family T E n)
  (W V : Matrix (T × R) T ℂ)

theorem insert_value (h : Fin n → E) (k : c.env) (p t : Fin n)
    (M N : E → CMatrix T) :
    (amp c (update (update (slots ι A B G h) t ((N (h t)).map C)) p ((M (h p)).map C)) k).map
      (bvalue W V) =
      lines c (inserted (filling ι A B G W V) p t M N) h k := by
  rw [amp_value, lines]
  congr 2
  funext j
  by_cases hp : j = p
  · subst j
    ext x y
    simp [inserted]
  by_cases ht : j = t
  · subst j
    ext x y
    simp [inserted,hp]
  rw [update_of_ne hp,update_of_ne ht,slots_value,inserted,update_of_ne hp,update_of_ne ht]

variable [DecidableEq R]

theorem mixed_amp (hd : Disjoint A B) (h : Fin n → E) (k : c.env)
    (a b : Entry T R) (x : X) (y : Y) :
    bvalue W V (mixed a b (amp c (slots ι A B G h) k y x)) =
      ∑ p ∈ A, ∑ t ∈ B,
        lines c (inserted (filling ι A B G W V) p t (unitSlot ι a) (unitSlot ι b)) h k y x := by
  have hr := amp_positions (.inr b) c (slots ι A B G h) k B
    (fun t => (unitSlot ι b (h t)).map C) (fun t => (slots_diff ι A B G hd h t b).2)
  have hr' := congrFun (congrFun hr y) x
  simp only [Matrix.map_apply,Matrix.sum_apply] at hr'
  rw [mixed,hr',map_sum,map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hl (t : Fin n) (ht : t ∈ B) := amp_positions (.inl a) c
    (update (slots ι A B G h) t ((unitSlot ι b (h t)).map C)) k A
    (fun p => (unitSlot ι a (h p)).map C) (left_after_right ι A B G hd h ht b a)
  have hl' := congrFun (congrFun (hl t ht) y) x
  simp only [Matrix.map_apply,Matrix.sum_apply] at hl'
  rw [hl',map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrFun (congrFun (insert_value c ι A B G W V h k p t
    (unitSlot ι a) (unitSlot ι b)) y) x

end

end QuantumSwitch.Paper.Lower.Pattern
