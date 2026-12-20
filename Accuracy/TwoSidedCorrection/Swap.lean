import Accuracy.TwoSidedCorrection.ProductRegisters

/-!
# The raw swap moments in (105)

The two distinct swaps have a common live register and generally do not
commute. We contract their ordered product against two independent copies
of the same program. The result is the square of its reduced density.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset

noncomputable section

variable {ι α r : Type*} [Fintype ι] [Fintype α] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq r]

def exchange (i : ι) (x : α × (ι → α)) : α × (ι → α) :=
  (x.2 i, Function.update x.2 i x.1)

def swap (i : ι) : Matrix ((α × (ι → α)) × r) ((α × (ι → α)) × r) ℂ :=
  act (exchange i)

omit [Fintype ι] [Fintype α] [DecidableEq α] in
theorem exchange_twice (i : ι) (x : α × (ι → α)) : exchange i (exchange i x) = x := by
  rcases x with ⟨a,u⟩
  simp [exchange]

omit [Fintype α] [Fintype r] in
theorem swap_adjoint (i : ι) : (swap (α := α) (r := r) i)ᴴ = swap i := by
  ext x y
  have hh : (exchange i y.1,y.2) = x ↔ (exchange i x.1,x.2) = y := by
    constructor
    · rintro rfl
      simp [exchange_twice]
    · rintro rfl
      simp [exchange_twice]
  simp [swap, act, hh]

theorem swap_product (i j : ι) :
    swap (α := α) (r := r) i * swap j = act (exchange j ∘ exchange i) := by
  rw [swap, act_apply]
  rfl

theorem swap_square (i : ι) :
    swap (α := α) (r := r) i * swap i = 1 := by
  rw [swap_product]
  ext x y
  simp [act, exchange_twice, Matrix.one_apply]

omit [Fintype α] [DecidableEq α] in
theorem copies_update (ρ : Matrix α α ℂ) (i : ι) (x : α) (u : ι → α) :
    copies ι ρ (Function.update u i x) u =
      ρ x (u i) * ∏ k ∈ univ.erase i, ρ (u k) (u k) := by
  rw [copies, Matrix.of_apply, ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]

omit [Fintype α] [DecidableEq α] in
theorem copies_update_pair (ρ : Matrix α α ℂ) {i j : ι} (hij : i ≠ j) (x y : α) (u : ι → α) :
    copies ι ρ (Function.update (Function.update u i x) j y) u =
      ρ x (u i) * ρ y (u j) * ∏ k ∈ (univ.erase i).erase j, ρ (u k) (u k) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [copies, Matrix.of_apply, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj,
    ← mul_assoc]
  congr 1
  · simp [hij]
  · refine prod_congr rfl fun k hk => ?_
    obtain ⟨hkj,hki⟩ := mem_erase.mp hk
    rw [Function.update_of_ne hkj, Function.update_of_ne (mem_erase.mp hki).1]

/-- One swap against independent copies. -/
theorem swap_mean (χ : Matrix α r ℂ) (hχ : (χ * χᴴ).trace = 1) (i : ι) :
    (embed α (copies ι χ))ᴴ * swap i * embed α (copies ι χ) = χ * χᴴ := by
  ext x y
  rw [swap, act_compression, copies_adjoint, copies_mul]
  let ρ := χ * χᴴ
  let f (y' : α) := if y' = y then ρ x y' else 0
  have h := sum_single ρ hχ i f
  have hf : ∑ a, f a = ρ x y := by simp [f]
  rw [hf] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun u _ => by simp [exchange, f, ρ, copies_update, ite_mul]

/-- Two different swaps, in the indicated order. No commutation step is used. -/
theorem swap_pair (χ : Matrix α r ℂ) (hχ : (χ * χᴴ).trace = 1) {i j : ι} (hij : i ≠ j) :
    (embed α (copies ι χ))ᴴ * (swap i * swap j) * embed α (copies ι χ) =
      (χ * χᴴ) * (χ * χᴴ) := by
  ext x y
  rw [swap_product, act_compression, copies_adjoint, copies_mul]
  let ρ := χ * χᴴ
  let f (z : α) := ρ x z * ρ z y
  let g (z : α) := if z = y then (1 : ℂ) else 0
  have h := sum_pair ρ hχ hij f g
  rw [show ∑ a, g a = 1 by simp [g], mul_one] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun u _ => ?_
  by_cases hy : u j = y <;>
    simp [exchange, Function.update_of_ne hij.symm, copies_update_pair _ hij, hy, f, g, ρ]

end

end QuantumSwitch.Accuracy.TwoSided.Program
