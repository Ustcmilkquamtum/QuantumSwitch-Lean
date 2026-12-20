import Accuracy.TwoSidedCorrection.ProductRegisters

/-!
# Independent local actions sharing one live register

Applying an operator to a single program produces a one-register response
and the untouched product on all other registers. The cross Gram matrix
for two different responses factors in the physically prescribed order.
This accounts for the off-diagonal terms in (98).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- A vector with explicitly named computational-basis coordinates. -/
def single (α : Type*) [DecidableEq α] (φ : β → ℂ) : Matrix (α × β) α ℂ :=
  Matrix.of fun x y => if x.1 = y then φ x.2 else 0

def productVector (ι : Type*) [Fintype ι] (φ : β → ℂ) (u : ι → β) := ∏ i, φ (u i)

def weight (φ : β → ℂ) := Matrix.diagonal fun a => (starRingEnd ℂ) (φ a) * φ a

def response (i : ι) (φ : β → ℂ) (W : Matrix (α × β) α ℂ) : Matrix (α × (ι → β)) α ℂ :=
  Matrix.of fun x y => W (x.1,x.2 i) y * ∏ j ∈ univ.erase i, φ (x.2 j)

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem weight_normalized {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1) :
    (weight φ).trace = 1 := by simpa [weight, Matrix.trace] using hφ

omit [DecidableEq β] [Fintype α] [Fintype β] in
theorem untouched (i : ι) (φ : β → ℂ) :
    response i φ (single α φ) = single α (productVector ι φ) := by
  ext ⟨x,u⟩ y
  simp [response, single, productVector, ite_mul, mul_prod_erase _ (fun k => φ (u k)) (mem_univ i)]

omit [DecidableEq α] in
theorem response_same {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1)
    (i : ι) (A B : Matrix (α × β) α ℂ) :
    (response i φ A)ᴴ * response i φ B = Aᴴ * B := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    response, Matrix.of_apply]
  refine sum_congr rfl fun a _ => ?_
  let f (b : β) := (starRingEnd ℂ) (A (a,b) x) * B (a,b) y
  refine Eq.trans ?_ (sum_single (weight φ) (weight_normalized hφ) i f)
  refine sum_congr rfl fun u _ => ?_
  simp only [f, weight, Matrix.diagonal_apply_eq, Complex.star_def, map_mul, map_prod, Finset.prod_mul_distrib]
  ring

omit [DecidableEq ι] [Fintype ι] [DecidableEq β] in
theorem single_compression (φ : β → ℂ) (A : Matrix (α × β) α ℂ) (x y : α) :
    ((single α φ)ᴴ * A) x y = ∑ v, (starRingEnd ℂ) (φ v) * A (x,v) y := by
  simp [single, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ), ite_mul,
    sum_ite_irrel]

theorem response_different {φ : β → ℂ} (hφ : ∑ a, (starRingEnd ℂ) (φ a) * φ a = 1)
    {i j : ι} (hij : i ≠ j) (A B : Matrix (α × β) α ℂ) :
    (response i φ A)ᴴ * response j φ B =
      ((single α φ)ᴴ * A)ᴴ * ((single α φ)ᴴ * B) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  let f (u : β) := (starRingEnd ℂ) (A (a,u) x) * φ u
  let g (u : β) := (starRingEnd ℂ) (φ u) * B (a,u) y
  have hsum := sum_pair (weight φ) (weight_normalized hφ) hij f g
  have hleft : (∑ u, f u) = (((single α φ)ᴴ * A)ᴴ) x a := by
    simp [f, Matrix.conjTranspose_apply, single_compression, mul_comm]
  have hright : (∑ u, g u) = ((single α φ)ᴴ * B) a y := (single_compression φ B a y).symm
  rw [hleft,hright] at hsum
  refine Eq.trans ?_ hsum
  refine sum_congr rfl fun u _ => ?_
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  simp only [response, Matrix.conjTranspose_apply, Matrix.of_apply, f, g, weight,
    Matrix.diagonal_apply_eq, Finset.prod_mul_distrib]
  rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hi, Finset.erase_right_comm (a := j) (b := i)]
  simp only [Complex.star_def, map_mul, map_prod]
  ring

/-- Act only on the live wire and the selected program. -/
def localAction (i : ι) (A : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × (ι → β)) (α × (ι → β)) ℂ :=
  Matrix.of fun x y => if Function.update x.2 i (y.2 i) = y.2
    then A (x.1,x.2 i) (y.1,y.2 i) else 0

omit [Fintype α] [DecidableEq α] in
theorem sum_replacements (i : ι) (u : ι → β) (F : (ι → β) → ℂ) :
    (∑ v, if Function.update u i (v i) = v then F v else 0) =
      ∑ b, F (Function.update u i b) := by
  rw [← sum_filter]
  refine sum_bij' (fun v _ => v i) (fun b _ => Function.update u i b)
    (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro b _
    simp
  · intro v hv
    exact (mem_filter.mp hv).2
  · intro b _
    simp
  · intro v hv
    rw [(mem_filter.mp hv).2]

theorem local_response (i : ι) (φ : β → ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    localAction i A * single α (productVector ι φ) = response i φ (A * single α φ) := by
  ext ⟨x,u⟩ z
  rw [Matrix.mul_apply, Fintype.sum_prod_type, response, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [localAction, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_replacements, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  have he : productVector ι φ (Function.update u i b) =
      φ b * ∏ j ∈ univ.erase i, φ (u j) := by
    rw [productVector, ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  by_cases hy : y = z <;> simp [single, he, hy, mul_assoc]

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem local_adjoint (i : ι) (A : Matrix (α × β) (α × β) ℂ) :
    (localAction i A)ᴴ = localAction i Aᴴ := by
  ext ⟨x,u⟩ ⟨y,v⟩
  have h : Function.update v i (u i) = u ↔ Function.update u i (v i) = v := by
    constructor
    · intro h
      rw [← h]
      simp
    · intro h
      rw [← h]
      simp
  simp [localAction, h, apply_ite (starRingEnd ℂ)]

end

end QuantumSwitch.Accuracy.TwoSided.Program
