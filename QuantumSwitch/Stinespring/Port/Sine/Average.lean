import QuantumSwitch.Stinespring.Port.Sine.Sectors

/-!
# The finite-sector average for deterministic port-based teleportation

A weighted sector has mass equal to the squared norm of its coefficients.
Its unnormalized fidelity is the squared norm of the one-box incidence sum,
divided by d². The total mass and total fidelity are computed exactly.
-/

namespace QuantumSwitch.Port.Sine

open Young Finset

noncomputable section

def mass (n : ℕ) (w : YoungDiagram → ℝ) := ∑ ν ∈ shapes (n+1), w ν ^ 2

def score (d n : ℕ) (w : YoungDiagram → ℝ) :=
  (d : ℝ)⁻¹ ^ 2 * ∑ μ ∈ shapes n, children n w μ ^ 2

theorem mass_weight (d L n : ℕ) :
    mass n (weight d L) =
      ∑ y : Config d L, if (shape y).card = n+1 then amp y ^ 2 else 0 := by
  simp only [mass, weight, push_sq, sum_push, mem_shapes]

theorem score_weight (d L n : ℕ) :
    score d n (weight d L) =
      (d : ℝ)⁻¹ ^ 2 * ∑ y : Config d L, if (shape y).card = n then lowerMass y else 0 := by
  rw [score]
  congr 1
  trans ∑ μ ∈ shapes n, push (lowerMass (d := d) (L := L)) μ
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [children_weight hμ, push_sq]
    rfl
  rw [sum_push]
  simp only [mem_shapes]

variable {d L : ℕ}

theorem sum_mass (hd : 0 < d) (hL : 0 < L) :
    ∑ n ∈ range (budget d L), mass n (weight d L) = 1 := by
  simp_rw [mass_weight]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (total_mass d hL)
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : amp y = 0
  · simp [hy]
  have hp := size_pos hd hy
  have hl := size_le y
  rw [Finset.sum_eq_single_of_mem ((shape y).card - 1) (Finset.mem_range.mpr (by omega))]
  · exact ite_eq_left (by omega)
  · intro n _ hn
    exact ite_eq_right (by omega)

theorem zero_boundary {y : Config d L} (h : budget d L ≤ (shape y).card) :
    lowerMass y = 0 := by
  have hz (i : Fin d) : amp (shift L i y) = 0 := by
    by_contra hne
    have hs := (shift_adds hne).size
    have hb := size_le (shift L i y)
    omega
  simp [lowerMass, hz]

theorem sum_score (hd : 0 < d) (hL : 0 < L) :
    ∑ n ∈ range (budget d L), score d n (weight d L) =
      1 - ((d - 1 : ℝ) / d) * Real.sin (angle L) ^ 2 := by
  simp_rw [score_weight]
  rw [← Finset.mul_sum, Finset.sum_comm, ← average_error hd hL]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (shape y).card < budget d L
  · simp [h]
  · simp [zero_boundary (Nat.le_of_not_lt h)]

end

end QuantumSwitch.Port.Sine
