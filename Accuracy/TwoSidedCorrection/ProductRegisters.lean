import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Product programs and register selection

Finite products are indexed by functions from the register type. This
makes replacement of one register by the live system an actual permutation
of basis coordinates, with no tensor association conventions left implicit.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset
open scoped Kronecker

noncomputable section

variable {ι α β γ r : Type*} [Fintype ι] [DecidableEq ι]

def copies (ι : Type*) [Fintype ι] (A : Matrix β α ℂ) : Matrix (ι → β) (ι → α) ℂ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

omit [DecidableEq ι] in
theorem copies_adjoint (A : Matrix β α ℂ) : (copies ι A)ᴴ = copies ι Aᴴ := by
  ext x y
  simp [copies]

theorem copies_mul [Fintype β] (A : Matrix γ β ℂ) (B : Matrix β α ℂ) :
    copies ι A * copies ι B = copies ι (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, copies, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => β) (fun i b => A (x i) b * B b (y i))).symm

theorem copies_trace [Fintype α] (A : Matrix α α ℂ) :
    (copies ι A).trace = ∏ _i : ι, A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, copies, Matrix.of_apply]
  exact (Fintype.prod_sum (κ := fun _ : ι => α) (fun _ a => A a a)).symm

theorem sum_single [Fintype α] (ρ : Matrix α α ℂ) (hρ : ρ.trace = 1)
    (i : ι) (f : α → ℂ) :
    ∑ u : ι → α, f (u i) * ∏ k ∈ univ.erase i, ρ (u k) (u k) = ∑ x, f x := by
  let g (k : ι) (a : α) := if k = i then f a else ρ a a
  have he (u : ι → α) :
      ∏ k, g k (u k) = f (u i) * ∏ k ∈ univ.erase i, ρ (u k) (u k) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [g]
    · exact prod_congr rfl fun k hk => by simp [g, (mem_erase.mp hk).1]
  have hm (k : ι) (hk : k ∈ univ.erase i) : ∑ a, g k a = 1 := by
    simpa [g, (mem_erase.mp hk).1, Matrix.trace] using hρ
  simp_rw [← he]
  rw [← Fintype.prod_sum (κ := fun _ : ι => α) g, ← mul_prod_erase _ _ (mem_univ i),
    prod_eq_one hm]
  simp [g]

theorem sum_pair [Fintype α] (ρ : Matrix α α ℂ) (hρ : ρ.trace = 1)
    {i j : ι} (hij : i ≠ j) (f g : α → ℂ) :
    (∑ u : ι → α, f (u i) * g (u j) *
      ∏ k ∈ (univ.erase i).erase j, ρ (u k) (u k)) = (∑ x, f x) * ∑ y, g y := by
  let w (k : ι) (a : α) := if k = i then f a else if k = j then g a else ρ a a
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have he (u : ι → α) :
      ∏ k, w k (u k) = f (u i) * g (u j) *
        ∏ k ∈ (univ.erase i).erase j, ρ (u k) (u k) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj, ← mul_assoc]
    congr 1
    · simp [w, hij.symm]
    · refine prod_congr rfl fun k hk => ?_
      obtain ⟨hkj, hki⟩ := mem_erase.mp hk
      simp [w, hkj, (mem_erase.mp hki).1]
  have hm (k : ι) (hk : k ∈ (univ.erase i).erase j) : ∑ a, w k a = 1 := by
    obtain ⟨hkj, hki⟩ := mem_erase.mp hk
    simpa [w, hkj, (mem_erase.mp hki).1, Matrix.trace] using hρ
  simp_rw [← he]
  rw [← Fintype.prod_sum (κ := fun _ : ι => α) w, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ hj, prod_eq_one hm]
  simp [w, hij.symm]

/-- Append a pure program with coefficient matrix χ, keeping the last
factor as its untouched purification. -/
def embed (α : Type*) [DecidableEq α] (χ : Matrix β r ℂ) : Matrix ((α × β) × r) α ℂ :=
  Matrix.of fun x y => if x.1.1 = y then χ x.1.2 x.2 else 0

theorem embed_isometry [Fintype α] [DecidableEq α] [Fintype β] [Fintype r]
    (χ : Matrix β r ℂ) (hχ : (χ * χᴴ).trace = 1) :
    (embed α χ)ᴴ * embed α χ = 1 := by
  ext x y
  have h : ∑ s, ∑ t, (starRingEnd ℂ) (χ s t) * χ s t = 1 := by
    simpa [Matrix.trace, Matrix.mul_apply, mul_comm] using hχ
  by_cases he : x = y <;>
    simp [embed, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite, sum_ite_irrel, he, h]
  grind

theorem copies_isometry [Fintype α] [DecidableEq α] [Fintype β] [Fintype r]
    (χ : Matrix β r ℂ) (hχ : (χ * χᴴ).trace = 1) :
    (embed α (copies ι χ))ᴴ * embed α (copies ι χ) = 1 := by
  apply embed_isometry
  rw [copies_adjoint, copies_mul, copies_trace, hχ]
  simp

/-- A permutation of the live register and the active part of the
program, tensored with the identity on the purification. -/
def act [DecidableEq α] [DecidableEq β] [DecidableEq r] (p : α × β → α × β) :
    Matrix ((α × β) × r) ((α × β) × r) ℂ :=
  Matrix.of fun x y => if (p x.1,x.2) = y then 1 else 0

theorem act_apply [Fintype α] [Fintype β] [Fintype r]
    [DecidableEq α] [DecidableEq β] [DecidableEq r]
    (p : α × β → α × β) (A : Matrix ((α × β) × r) γ ℂ) :
    act p * A = A.submatrix (fun x => (p x.1,x.2)) id := by
  ext i j
  simp [act, Matrix.mul_apply]

theorem act_compression [Fintype α] [Fintype β] [Fintype r]
    [DecidableEq α] [DecidableEq β] [DecidableEq r]
    (χ : Matrix β r ℂ) (p : α × β → α × β) (x y : α) :
    ((embed α χ)ᴴ * act (r := r) p * embed α χ : Matrix α α ℂ) x y =
      ∑ u, if (p (x,u)).1 = y then (χ * χᴴ) (p (x,u)).2 u else 0 := by
  rw [Matrix.mul_assoc, act_apply]
  simp [embed, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite (starRingEnd ℂ),
    ite_mul, mul_ite, sum_ite_irrel, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Program
