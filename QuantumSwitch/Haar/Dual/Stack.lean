import QuantumSwitch.Haar.Dual.Polynomial
import QuantumSwitch.Haar.Contraction

/-!
# Packing a family of coefficients into the mixed tensor action

The matrix units on the distinguished leg are orthonormal for the
Hilbert--Schmidt inner product, including after restriction to each
ordinary Young summand.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K]
  {n : ℕ} (ι : K ↪ T) (M : K → T → CMatrix (Words n T))

def stack : CMatrix (Space T n) :=
  Matrix.of fun p q => ∑ i, if ι i = q.1 then M i p.1 p.2 q.2 else 0

omit [Fintype T] in
theorem stack_apply (i : K) (a : T) (x y : Words n T) :
    stack ι M (a,x) (ι i,y) = M i a x y := by
  classical
  simp [stack, ι.injective.eq_iff]

omit [Fintype T] in
theorem stack_zero {b : T} (hb : ¬ ∃ i, ι i = b) (a : T) (x y : Words n T) :
    stack ι M (a,x) (b,y) = 0 := by
  simp [stack, fun i => show ι i ≠ b from fun e => hb ⟨i,e⟩]

theorem stack_left (X : CMatrix (Words n T)) :
    amp T X * stack ι M = stack ι (fun i a => X * M i a) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [amp_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq]
  by_cases hb : ∃ i, ι i = b
  · obtain ⟨i,rfl⟩ := hb
    simp only [stack_apply, Matrix.mul_apply]
  · simp [stack_zero _ _ hb]

theorem stack_right (X : CMatrix (Words n T)) :
    stack ι M * amp T X = stack ι (fun i a => M i a * X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [amp_apply, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
  by_cases hb : ∃ i, ι i = b
  · obtain ⟨i,rfl⟩ := hb
    simp only [stack_apply, Matrix.mul_apply]
  · simp [stack_zero _ _ hb]

theorem stack_equivariant (h : ∀ i a, Symmetric (M i a)) : Equivariant (stack ι M) := by
  intro g
  unfold Commute SemiconjBy
  rw [stack_left, stack_right]
  exact congrArg (stack ι) (funext fun i => funext fun a => (h i a g).eq)

omit [Fintype T] in
theorem stack_columns (h : ∀ i a, Columns ι (M i a)) (p : Space T n)
    (b : T) (y : Words n T) (hy : ¬ ∃ z : Words n K, ι ∘ z = y) :
    stack ι M p (b,y) = 0 := by
  simp [stack, fun i a x => h i a x y hy]

omit [DecidableEq T] in
theorem selected {A : Type} [AddCommMonoid A] (f : T → A)
    (h : ∀ b, (¬ ∃ i, ι i = b) → f b = 0) :
    ∑ b, f b = ∑ i, f (ι i) := by
  classical
  rw [← sum_subset (subset_univ (univ.image ι)) (fun b _ hb => h b (by simpa using hb))]
  exact sum_image ι.injective.injOn

theorem stack_hs :
    hs (stack ι M) = ∑ i, ∑ a, hs (M i a) := by
  simp only [hs_formula, Fintype.sum_prod_type]
  rw [selected ι _ (by intro b hb; simp [stack_zero ι M hb])]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [stack_apply]

theorem stack_height [DecidableEq K] (h : ∀ i a, Symmetric (M i a))
    (hh : ∀ i a, Columns ι (M i a)) {μ : YoungDiagram}
    (hμ : μ.card = n) (hd : Fintype.card K < μ.colLen 0) :
    amp T (schur T n μ) * stack ι M = 0 := by
  have hz i a : schur T n μ * M i a = 0 := by
    rw [← (mean_commute (h i a) (schur_algebra _ _ _)).eq]
    exact (hh i a).height ι hμ hd
  rw [stack_left]
  ext
  simp [stack, hz]

theorem stack_coeff {f : K → T → Poly T K}
    (h : ∀ i a, coeff (rep n) (M i a) = evaluate ι (f i a)) :
    coeff (rho n) (stack ι M) = contraction ι f := by
  funext U
  rw [coeff_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [selected ι _ (by intro b hb; simp [stack_zero ι M hb])]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← h i a, coeff_apply]
  simp only [stack_apply, rho_apply, Complex.star_def, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QuantumSwitch.Haar.Dual
