import Paper.Lower.Pattern.Insert

/-!
# The actual embedded calls and the double replacement are isometries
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

variable {n : ℕ} {T X L : Register} {R : Type} [Fintype R]
  (ι : R ↪ T × T) (A B : Finset (Fin n)) (G : Family T (T × T) n)

theorem block_inner (W : Matrix (T × R) T ℂ) : innerStep (block W) (block W) = Wᴴ * W := by
  ext x y
  simp only [innerStep, Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    block, Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

def filled (b : Base T (T × T) n)
    {W V : Matrix (T × R) T ℂ} (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    Base T (T × T) n where
  family := filling ι A B b.family W V
  iso p := by
    unfold filling
    split
    · rw [embed_inner,block_inner,hw]
    split
    · rw [embed_inner,block_inner,hv]
    exact b.iso p

def replacedBoth [Nonempty T] (b : Base T (T × T) n) (p t : Fin n) :
    Base T (T × T) n where
  family := inserted b.family p t (replaced T) (replaced T)
  iso j := by
    by_cases hp : j = p
    · subst j; simpa [inserted] using replaced_iso T
    by_cases ht : j = t
    · subst j; simpa [inserted,hp] using replaced_iso T
    simpa [inserted,hp,ht] using b.iso j

theorem openings_weight [Nonempty T] (c : Comb T X (L.tensor T) n)
    (b : Base T (T × T) n) (z : T × X → ℂ) (p t : Fin n) :
    weight (openings c b.family z p t) = weight z :=
  prepared_weight c (replacedBoth b p t) z

variable (c : Comb T X (L.tensor T) n) (z : T × X → ℂ) (l : L) (d : T × T)
  {p t j : Fin n}

theorem H_vacant (o : Records c) (ho : H c G z l d p t o ≠ 0) :
    o.1 p = d ∧ o.1 t = d := by
  by_contra hh
  exact ho (by simp [H,bras,hh])

theorem H_active {A : R → CMatrix T} (he : G j = embed ι A)
    (hp : j ≠ p) (ht : j ≠ t) (o : Records c) (ho : H c G z l d p t o ≠ 0) :
    ∃ x, o.1 j = ι x := by
  by_contra hn
  have hh (a b u : T) :
      slotState c l p t (openings c G z p t) o.1 o.2 a b u = 0 := by
    rw [slotState,openings,prepared_apply]
    have hg := lines_zero (c := c) (inserted G p t (replaced T) (replaced T)) j
      (pair p t o.1 (a,u) (u,b)) o.2 (by
        rw [pair_other hp ht,inserted,update_of_ne hp,update_of_ne ht,he]
        exact embed_zero ι A (not_exists.mp hn))
    simp [hg]
  exact ho (by simp [H,bras,hh])

end

end QuantumSwitch.Paper.Lower.Pattern
