import QuantumSwitch.Stinespring.Port.Sine.Profile
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The product profile on d rows

We include a zero site at the start of every row interval. Translation by
one position is then a bijection of the enlarged finite interval. The
wrap-around term vanishes because its amplitude contains the zero site.
-/

namespace QuantumSwitch.Port.Sine

open Real Finset

noncomputable section

abbrev Config (d L : ℕ) := Fin d → Fin (L+1)

variable {d L : ℕ}

def amp (y : Config d L) : ℝ := ∏ i, site L (y i)

def shift (L : ℕ) (i : Fin d) : Equiv.Perm (Config d L) :=
  Equiv.addRight (fun j => if j = i then 1 else 0)

theorem shift_apply (i j : Fin d) (y : Config d L) :
    shift L i y j = y j + if j = i then 1 else 0 := rfl

theorem amp_nonneg (y : Config d L) : 0 ≤ amp y :=
  Finset.prod_nonneg fun _ _ => site_nonneg _

theorem amp_nonzero {y : Config d L} (h : amp y ≠ 0) (i : Fin d) : y i ≠ 0 := by
  intro he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (he ▸ site_zero L))

theorem total_mass (d : ℕ) (h : 0 < L) : ∑ y : Config d L, amp y ^ 2 = 1 := by
  simp only [amp, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun _ : Fin d => fun x : Fin (L+1) => site L x ^ 2)]
  simp [site_sum h]

private theorem cross_site (h : 0 < L) (i j k : Fin d) (hne : i ≠ j) :
    (∑ x : Fin (L+1), site L (x + if k = i then 1 else 0) *
      site L (x + if k = j then 1 else 0)) =
      (if k = i then cos (angle L) else 1) * (if k = j then cos (angle L) else 1) := by
  by_cases hi : k = i
  · subst k
    simp only [ite_true, ite_eq_right hne, add_zero, mul_one]
    simpa only [mul_comm] using site_overlap h
  by_cases hj : k = j
  · simp [hj, Ne.symm hne, site_overlap h]
  simp [hi, hj, ← sq, site_sum h]

theorem cross (h : 0 < L) (i j : Fin d) :
    (∑ y : Config d L, amp (shift L i y) * amp (shift L j y)) =
      if i = j then 1 else cos (angle L) ^ 2 := by
  by_cases hne : i = j
  · subst j
    simp only [ite_true, ← sq]
    exact (Equiv.sum_comp (shift L i) (fun y => amp y ^ 2)).trans (total_mass d h)
  rw [ite_eq_right hne]
  simp only [amp, shift_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k : Fin d => fun x : Fin (L+1) =>
    site L (x + if k = i then 1 else 0) * site L (x + if k = j then 1 else 0))]
  simp_rw [fun k => cross_site h i j k hne]
  rw [Finset.prod_mul_distrib]
  simp [sq]

def lowerMass (y : Config d L) : ℝ := (∑ i, amp (shift L i y)) ^ 2

theorem overlap_sum (d : ℕ) (h : 0 < L) :
    (∑ y : Config d L, lowerMass y) =
      (d : ℝ) + d * (d - 1 : ℝ) * cos (angle L) ^ 2 := by
  have he' (y : Config d L) :
      lowerMass y = ∑ i, ∑ j, amp (shift L i y) * amp (shift L j y) := by
    rw [lowerMass, sq, Finset.sum_mul_sum]
  simp_rw [he']
  rw [Finset.sum_comm]
  have he (i : Fin d) :
      (∑ y : Config d L, ∑ j, amp (shift L i y) * amp (shift L j y)) =
        1 + (d - 1 : ℝ) * cos (angle L) ^ 2 := by
    rw [Finset.sum_comm]
    have hs (j : Fin d) :
        (∑ y : Config d L, amp (shift L i y) * amp (shift L j y)) =
        (if i = j then 1 - cos (angle L) ^ 2 else 0) + cos (angle L) ^ 2 := by
      rw [cross h]
      split <;> ring
    simp_rw [hs]
    rw [Finset.sum_add_distrib]
    simp
    ring
  simp_rw [he]
  simp
  ring

theorem average_error (hd : 0 < d) (h : 0 < L) :
    (d : ℝ)⁻¹ ^ 2 * (∑ y : Config d L, lowerMass y) =
      1 - ((d - 1 : ℝ) / d) * sin (angle L) ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hc : cos (angle L) ^ 2 = 1 - sin (angle L) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (angle L)]
  rw [overlap_sum d h, hc]
  field_simp
  ring

end

end QuantumSwitch.Port.Sine
