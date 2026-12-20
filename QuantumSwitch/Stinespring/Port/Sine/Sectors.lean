import QuantumSwitch.Stinespring.Port.Sine.Parents

/-!
# Grouping the profile by Young diagram

The upward sum in the teleportation fidelity sums over one-box
extensions. On the chosen row intervals it equals a sum of translated
profiles, with the endpoint zeros accounting for all boundary terms.
-/

namespace QuantumSwitch.Port.Sine

open Young Finset
open scoped Classical

noncomputable section

variable {d L n : ℕ}

def push (f : Config d L → ℝ) (μ : YoungDiagram) :=
  ∑ y, if shape y = μ then f y else 0

theorem push_shape (f : Config d L → ℝ) (z : Config d L) : push f (shape z) = f z := by
  simp [push, injective_shape.eq_iff]

theorem push_sq (f : Config d L → ℝ) (μ : YoungDiagram) :
    push f μ ^ 2 = push (fun y => f y ^ 2) μ := by
  by_cases h : ∃ y : Config d L, shape y = μ
  · obtain ⟨z,rfl⟩ := h
    rw [push_shape, push_shape]
  · push Not at h
    simp [push, h]

theorem sum_push (s : Finset YoungDiagram) (f : Config d L → ℝ) :
    ∑ μ ∈ s, push f μ = ∑ y, if shape y ∈ s then f y else 0 := by
  unfold push
  rw [Finset.sum_comm]
  simp

theorem weighted_push (s : Finset YoungDiagram) (f : Config d L → ℝ) (p : YoungDiagram → ℝ) :
    ∑ μ ∈ s, p μ * push f μ =
      ∑ y, if shape y ∈ s then p (shape y) * f y else 0 := by
  simp only [push, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

def weight (d L : ℕ) : YoungDiagram → ℝ := push (amp (d := d) (L := L))

theorem weight_nonneg (d L : ℕ) (μ : YoungDiagram) : 0 ≤ weight d L μ :=
  Finset.sum_nonneg fun y _ => by split <;> [exact amp_nonneg y; exact le_rfl]

theorem weight_height {μ : YoungDiagram} (h : weight d L μ ≠ 0) : μ.colLen 0 ≤ d := by
  by_contra! he
  apply h
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right]
  rintro rfl
  exact (not_le.mpr he) (height_le y)

def children (n : ℕ) (f : YoungDiagram → ℝ) (μ : YoungDiagram) :=
  ∑ ν ∈ shapes (n+1), if Branch μ ν then f ν else 0

private theorem parents_sum (μ : YoungDiagram) (z : Config d L) :
    (if Branch μ (shape z) then amp z else 0) =
      ∑ i, if shape ((shift L i).symm z) = μ then amp z else 0 := by
  by_cases hz : amp z = 0
  · simp [hz]
  by_cases hb : Branch μ (shape z)
  · obtain ⟨i,rfl⟩ := exists_parent hz hb
    rw [ite_eq_left hb, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right (fun h => hji (parent_unique hz h))
    · simp
  · rw [ite_eq_right hb]
    symm
    refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
    rintro rfl
    exact hb ⟨_,parent hz i⟩

def translates (y : Config d L) : ℝ := ∑ i, amp (shift L i y)

theorem children_weight {μ : YoungDiagram} (hμ : μ ∈ shapes n) (d L : ℕ) :
    children n (weight d L) μ = push (translates (d := d) (L := L)) μ := by
  have h := weighted_push (shapes (n+1)) (amp (d := d) (L := L))
    (fun ν => if Branch μ ν then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  have h' (z : Config d L) :
      (if shape z ∈ shapes (n+1) then if Branch μ (shape z) then amp z else 0 else 0) =
        ∑ i, if shape ((shift L i).symm z) = μ then amp z else 0 := by
    rw [← parents_sum]
    by_cases hb : Branch μ (shape z)
    · obtain ⟨p,hp⟩ := hb
      rw [ite_eq_left (mem_shapes.mpr (hp.size.trans (congrArg (·+1) (mem_shapes.mp hμ))))]
    · simp [hb]
  rw [children, weight, h]
  simp_rw [h']
  rw [Finset.sum_comm]
  have he (i : Fin d) :
      (∑ z : Config d L, if shape ((shift L i).symm z) = μ then amp z else 0) =
        ∑ y : Config d L, if shape y = μ then amp (shift L i y) else 0 := by
    rw [← Equiv.sum_comp (shift L i)]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : shape y = μ <;> simp [hy, translates]

end

end QuantumSwitch.Port.Sine
