import Accuracy.Optimal.Moderate.Preserve
import Accuracy.Lower.Frame.MatrixBounds

/-!
# Resolving a list locally into retained tensor factors and scalar outcomes

The retained coordinates are selected by the outcome none. Arbitrary
operators on the retained word can be pulled back to the original word.
The first-row cutoff is preserved for every individual outcome.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Young Shared Equiv Lower Lower.Frame
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} {T D : Type}
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

def chosen (w : Words n (Option T)) := Finset.univ.filter fun i => w i = none

omit [Fintype T] [DecidableEq T] in
@[simp] theorem mem_chosen (w : Words n (Option T)) (i : Fin n) :
    i ∈ chosen w ↔ w i = none := by simp [chosen]

def dropped (B : CMatrix T) (e : Option T) (x : T) : ℂ := e.elim 0 (fun y => B y x)

def scalar (B : CMatrix T) (w : Words n (Option T)) (x : Words n T) : ℂ :=
  ∏ i ∈ (chosen w)ᶜ, dropped B (w i) (x i)

def piece (A : Matrix D T ℂ) (B : CMatrix T) (w : Words n (Option T)) :
    Matrix (Words (chosen w).card D) (Words n T) ℂ :=
  Matrix.of fun y x =>
    Words.tensor (fun _ => A) y (x ∘ inside (chosen w)) * scalar B w x

omit [Fintype T] [DecidableEq T] in
theorem scalar_swap (B : CMatrix T) (w : Words n (Option T)) (x : Words n T)
    (i j : Fin (chosen w).card) :
    scalar B w (x ∘ swap (inside (chosen w) i) (inside (chosen w) j)) = scalar B w x := by
  refine Finset.prod_congr rfl fun t ht => ?_
  have h (a : Fin (chosen w).card) : t ≠ inside (chosen w) a := by
    rintro rfl
    exact Finset.mem_compl.mp ht (inside_mem _ _)
  rw [Function.comp_apply,swap_apply_of_ne_of_ne (h i) (h j)]

theorem piece_swap (A : Matrix D T ℂ) (B : CMatrix T) (w : Words n (Option T))
    (i j : Fin (chosen w).card) :
    S (wires D _) i j * piece A B w =
      piece A B w * S (wires T _) (inside (chosen w) i) (inside (chosen w) j) := by
  let f := inside (chosen w)
  ext y x
  have he : (S (wires D _) i j * piece A B w) y x = piece A B w (y ∘ swap i j) x :=
    wires_mul (swap i j) (fun z => piece A B w z x) y
  rw [he, Matrix.mul_apply, Finset.sum_eq_single_of_mem
    (x ∘ swap (f i) (f j)) (Finset.mem_univ _)]
  · rw [wires_swap,ite_eq_left rfl,mul_one]
    unfold f
    simp only [piece, Matrix.of_apply, scalar_swap, Words.tensor_entry, Function.comp_apply]
    congr 1
    refine Fintype.prod_equiv (swap i j) _ _ (fun a => ?_)
    have hm : swap (f i) (f j) (f (swap i j a)) = f a := by
      by_cases hi : a = i
      · simp [hi]
      by_cases hj : a = j
      · simp [hj]
      rw [swap_apply_of_ne_of_ne hi hj,
        swap_apply_of_ne_of_ne (f.injective.ne hi) (f.injective.ne hj)]
    exact congrArg (fun z => A (y (swap i j a)) (x z)) hm.symm
  · intro z _ hz
    rw [wires_swap,ite_eq_right hz,mul_zero]

theorem piece_rows (A : Matrix D T ℂ) (B : CMatrix T) (w : Words n (Option T))
    {h : ℕ} {v : Words n T → ℂ} (hv : rowCut T n h *ᵥ v = v) :
    rowCut D (chosen w).card h *ᵥ (piece A B w *ᵥ v) = piece A B w *ᵥ v :=
  rows_embedding _ (inside (chosen w)).toEmbedding (piece_swap A B w) hv

def effect (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D) (e : Option T) :
    CMatrix T :=
  match e with
  | none => Aᴴ * M * A
  | some y => Matrix.of fun i j => conj (B y i) * B y j

omit [Fintype T] [DecidableEq T] [DecidableEq D] in
theorem effect_dropped (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D)
    {e : Option T} (h : e ≠ none) (i j : T) :
    effect A B M e i j = conj (dropped B e i) * dropped B e j := by
  cases e with
  | none => contradiction
  | some _ => rfl

omit [Fintype T] [DecidableEq T] [DecidableEq D] in
theorem piece_pullback (A : Matrix D T ℂ) (B : CMatrix T) (w : Words n (Option T))
    (M : Fin n → CMatrix D) :
    (piece A B w)ᴴ * Words.tensor (M ∘ inside (chosen w)) * piece A B w =
      Words.tensor (fun t => effect A B (M t) (w t)) := by
  let f := inside (chosen w)
  let U := Words.tensor (fun _ : Fin (chosen w).card => A)
  ext x y
  have hp : ((piece A B w)ᴴ * Words.tensor (M ∘ f) * piece A B w) x y =
      (Uᴴ * Words.tensor (M ∘ f) * U) (x ∘ f) (y ∘ f) *
        (conj (scalar B w x) * scalar B w y) := by
    simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply,
      piece,Matrix.of_apply,show ∀ x : ℂ, star x = conj x from fun _ => rfl,map_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    unfold U f
    ring
  rw [hp]
  unfold U f
  rw [Words.tensor_adjoint,Words.tensor_mul,Words.tensor_mul,
    Words.tensor_entry, Words.tensor_entry, ← Finset.prod_mul_prod_compl (chosen w),
    ← prod_inside (chosen w)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [(mem_chosen w _).mp (inside_mem _ _)]
    rfl
  · rw [scalar,scalar,map_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact (effect_dropped A B (M i) (mt (mem_chosen w i).mpr (Finset.mem_compl.mp hi)) _ _).symm

end QuantumSwitch.Accuracy.Optimal.Moderate
