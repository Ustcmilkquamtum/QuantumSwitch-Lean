import QuantumSwitch.Haar.Dual.FormalTensor

/-!
# Selecting a tensor index pair and differentiating

The adjoint of adjoining a fixed factor selects that index pair.
For a simultaneously symmetric coefficient, the n+1 terms in formal
differentiation make identical contributions, even for repeated letters.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {n : ℕ} (ι : K ↪ T)

def pick (M : CMatrix (Words (n+1) T)) (a b : T) : CMatrix (Words n T) :=
  M.submatrix (snoc a) (snoc b)

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem snoc_map (b : K) (y : Words n K) :
    ι ∘ snoc b y = snoc (ι b) (ι ∘ y) := by
  funext i
  induction i using Fin.lastCases <;> simp

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem pick_columns {M : CMatrix (Words (n+1) T)} (h : Columns ι M) (a b : T) :
    Columns ι (pick M a b) := by
  intro x y hy
  apply h
  rintro ⟨z,hz⟩
  refine hy ⟨trim z,funext fun j => ?_⟩
  simpa [trim] using congrFun hz j.castSucc

omit [Fintype T] [Fintype K] in
theorem differentiate_product (x : Words n T) (y : Words n K) (a : T) (u : K)
    (s : Finset (Fin n)) :
    MvPolynomial.pderiv (a,u) (∏ j ∈ s, MvPolynomial.X (x j, y j) : Poly T K) =
      ∑ i ∈ s, if (x i,y i) = (a,u) then
        ∏ j ∈ s.erase i, MvPolynomial.X (x j, y j) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [prod_insert hr, MvPolynomial.pderiv_mul, ih, sum_insert hr, erase_insert hr,
      Finset.mul_sum]
    congr 1
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, ite_mul]
    · refine sum_congr rfl fun i hi => ?_
      have hir : i ≠ r := ne_of_mem_of_not_mem hi hr
      rw [erase_insert_of_ne hir.symm, prod_insert (notMem_mono (erase_subset _ _) hr),
        mul_ite, mul_zero]

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem erase_mon (x : Words (n+1) T) (y : Words (n+1) K) (i : Fin (n+1)) :
    (∏ j ∈ univ.erase i, MvPolynomial.X (x j, y j) : Poly T K) =
      mon (trim (x ∘ shift i)) (trim (y ∘ shift i)) := by
  apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := ℂ) (x i, y i))
  rw [prod_erase_mul _ _ (mem_univ i)]
  change mon x y = _
  rw [← mon_move x y (shift i), mon, Fin.prod_univ_castSucc, Function.comp_apply,
    Function.comp_apply, shift_first]
  rfl

def hit (a : T) (u : K) (i : Fin (n+1)) (x : Words (n+1) T) (y : Words (n+1) K) :
    Poly T K :=
  if (x i,y i) = (a,u) then mon (trim (x ∘ shift i)) (trim (y ∘ shift i)) else 0

omit [Fintype T] [Fintype K] in
theorem hit_move (a : T) (u : K) (i : Fin (n+1)) (x : Words (n+1) T)
    (y : Words (n+1) K) :
    hit a u (Fin.last n) (moveWord T (shift i) x) (moveWord K (shift i) y) = hit a u i x y := by
  change hit a u (Fin.last n) (x ∘ shift i) (y ∘ shift i) = _
  simp [hit]

omit [Fintype T] [Fintype K] in
theorem derivative_mon (x : Words (n+1) T) (y : Words (n+1) K) (a : T) (u : K) :
    MvPolynomial.pderiv (a,u) (mon x y) = ∑ i, hit a u i x y := by
  simp only [mon, differentiate_product, erase_mon, hit]

omit [Fintype T] [Fintype K] in
theorem hit_last (a b : T) (u v : K) (x : Words n T) (y : Words n K) :
    hit a u (Fin.last n) (snoc b x) (snoc v y) =
      if (b,v) = (a,u) then mon x y else 0 := by
  have hx : trim (snoc b x) = x := funext (snoc_cast _ _)
  have hy : trim (snoc v y) = y := funext (snoc_cast _ _)
  simp [hit,hx,hy]

def marked (M : CMatrix (Words (n+1) T)) (a : T) (u : K) (i : Fin (n+1)) : Poly T K :=
  ∑ x, ∑ y, conj (M x (ι ∘ y)) • hit a u i x y

theorem marked_move {M : CMatrix (Words (n+1) T)} (hc : Symmetric M)
    (a : T) (u : K) (i : Fin (n+1)) :
    marked ι M a u i = marked ι M a u (Fin.last n) := by
  refine Fintype.sum_equiv (moveWord T (shift i)) _ _ fun x => ?_
  refine Fintype.sum_equiv (moveWord K (shift i)) _ _ fun y => ?_
  rw [hit_move, show M (moveWord T (shift i) x) (ι ∘ moveWord K (shift i) y) =
    M x (ι ∘ y) from symmetric_apply hc (shift i) x (ι ∘ y)]

theorem marked_last (M : CMatrix (Words (n+1) T)) (a : T) (u : K) :
    marked ι M a u (Fin.last n) = form ι (pick M a (ι u)) := by
  rw [marked, ← Equiv.sum_comp (splitEnd T n).symm, Fintype.sum_prod_type]
  have he (x : Words (n+1) T) :
      (∑ y : Words (n+1) K, conj (M x (ι ∘ y)) • hit a u (Fin.last n) x y) =
      ∑ v, ∑ y : Words n K, conj (M x (ι ∘ snoc v y)) • hit a u (Fin.last n) x (snoc v y) := by
    rw [← Equiv.sum_comp (splitEnd K n).symm, Fintype.sum_prod_type]
    rfl
  simp only [he, show ∀ b : T, ∀ x : Words n T, (splitEnd T n).symm (b,x) = snoc b x
    from fun _ _ => rfl, hit_last, Prod.mk.injEq, ite_and, smul_ite, smul_zero,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq', snoc_map]
  rfl

theorem derivative_form {M : CMatrix (Words (n+1) T)} (hc : Symmetric M)
    (a : T) (u : K) :
    MvPolynomial.pderiv (a,u) (form ι M) =
      ((n : ℂ) + 1) • form ι (pick M a (ι u)) := by
  have he : MvPolynomial.pderiv (a,u) (form ι M) = ∑ i, marked ι M a u i := by
    simp only [form, map_sum, pderiv_smul, derivative_mon, Finset.smul_sum, marked]
    rw [sum_comm (f := fun i x =>
      ∑ y, conj (M x (ι ∘ y)) • hit a u i x y)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  simp only [fun i => marked_move ι hc a u i, marked_last, sum_const,
    card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one]

end QuantumSwitch.Haar.Dual
