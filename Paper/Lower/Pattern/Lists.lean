import Paper.Lower.Pattern.Loss

/-!
# Compatibility of the two physical lists with both orders of the Bell bras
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

open Coherent (Lists kept kept_ne)

variable {N m n q k : ℕ} {T X L : Register} {R : Type} [Fintype R]
  (c : Comb T X (L.tensor T) N) (b : Base T (T × T) N)
  (z : T × X → ℂ) (l : L) (d : T × T) (ι : R ↪ T × T)
  (D : Lists N (m+1) (n+1)) {A B : R → CMatrix T}
  (he : ∀ p, b.family (D.left p) = embed ι A) (hf : ∀ t, b.family (D.right t) = embed ι B)

include he hf in
theorem supported_pair :
    D.Supported ι d (H c b.family z l d) ∧
    D.Supported ι d (fun p t => H c b.family z l d t p) := by
  constructor
  · intro p t o ho
    refine ⟨H_vacant b.family c z l d o ho,?_,?_⟩
    · intro i hi
      exact H_active ι b.family c z l d (he i) (D.left.injective.ne hi) (D.sep i t) o ho
    · intro i hi
      exact H_active ι b.family c z l d (hf i) (D.sep p i).symm (D.right.injective.ne hi) o ho
  · intro p t o ho
    have hv := H_vacant b.family c z l d o ho
    refine ⟨⟨hv.2,hv.1⟩,?_,?_⟩
    · intro i hi
      exact H_active ι b.family c z l d (he i) (D.sep i t) (D.left.injective.ne hi) o ho
    · intro i hi
      exact H_active ι b.family c z l d (hf i) (D.right.injective.ne hi) (D.sep p i).symm o ho

variable [DecidableEq R] [Nonempty R] [Nonempty T] {a : ℝ}

omit [Nonempty R] in
theorem discarded_sum {E K : Type} [Fintype E] [DecidableEq E] [Fintype K]
    (ι : R ↪ E) (h : Coherent.PairFamily N E K)
    (hm : m+1 ≤ q) (hn : n+1 ≤ q) (ha : 0 ≤ a)
    (hh : ∀ p t, weight (h (D.left p) (D.right t) - D.trim ι h p t k) ≤ 2*a) :
    D.discarded ι h k ≤ 2 * (q : ℝ)^2 * a := by
  refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ => hh p t) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = 2 * (((m+1 : ℕ) : ℝ) * (n+1 : ℕ)) * a := by ring
    _ ≤ 2 * (q : ℝ)^2 * a := by
      rw [sq]
      gcongr

include he hf in
theorem discarded_pair (hm : m+1 ≤ q) (hn : n+1 ≤ q) (hz : weight z = 1)
    (ha : TailBound A q k a) (hb : TailBound B q k a) :
    D.discarded ι (H c b.family z l d) k ≤ 2 * (q : ℝ)^2 * a ∧
    D.discarded ι (fun p t => H c b.family z l d t p) k ≤ 2 * (q : ℝ)^2 * a := by
  have he' (p : Fin (m+1)) (i : Fin m) :
      b.family (kept D.left p i) = embed ι A := he (p.succAbove i)
  have hf' (t : Fin (n+1)) (i : Fin n) :
      b.family (kept D.right t i) = embed ι B := hf (t.succAbove i)
  have xe (p : Fin (m+1)) (t : Fin (n+1)) (i : Fin m) :
      kept D.left p i ≠ D.right t := D.sep (p.succAbove i) t
  have xf (p : Fin (m+1)) (t : Fin (n+1)) (i : Fin n) :
      kept D.right t i ≠ D.left p := (D.sep p (t.succAbove i)).symm
  constructor
  · refine discarded_sum D ι _ hm hn ha.nonneg fun p t => ?_
    exact paired_loss c b z l d ι _ _ (D.sep p t) (kept_ne p D.left) (xe p t)
      (xf p t) (kept_ne t D.right) (he' p) (hf' t)
      (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn) hz ha hb
  · refine discarded_sum D ι _ hm hn ha.nonneg fun p t => ?_
    exact paired_loss c b z l d ι _ _ (D.sep p t).symm (xe p t) (kept_ne p D.left)
      (kept_ne t D.right) (xf p t) (he' p) (hf' t)
      (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hn) hz ha hb

end

end QuantumSwitch.Paper.Lower.Pattern
