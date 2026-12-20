import Accuracy.Lower.Frame.Bundle

/-!
# Full and truncated sums over matrix directions

These are the squared matrix-unit estimates obtained by taking the
auxiliary operator in the ordered estimates to be a direct sum.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R S : Type} [DecidableEq R] [Fintype R]
  [DecidableEq S] [Fintype S]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {u : Fin n} {D : Matrix (S × Fin k) (R × Fin k) ℂ}

namespace Location

theorem prefix_units (hB : B.Fits b) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hv : v ∈ sector C R (b.before 0)) (u : Fin n) :
    ∑ l, weight (prior B.slots (B.first c d mask (withUnit R l) v) u) ≤
      16 * (k : ℝ)^2 * n * weight v := by
  have he := first_bound hB hcd mask (units_bound k R) (by positivity) hv
  have hp := (Base.prior_bound (first_last hB hcd mask (units k R) hv) u).trans he
  rw [weight_expose_inner] at hp
  simp only [prior, map_sum, expose_first] at hp
  exact hp.trans (le_of_eq (by ring))

theorem ordered_units [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hv : v ∈ sector C R (b.before 0)) :
    ∑ l, weight (B.ordered A c d mask (withUnit R l) D v) ≤
      1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2 * weight v := by
  have h := ordered_bound hkn hB hA hBA hcd mask (units_bound k R) (by positivity)
    (keep_side hD) hv
  rw [weight_expose] at h
  simp only [expose_ordered] at h
  refine h.trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem expose_ordered_rev (B A : Location k n) (c d : Bit) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (l : Pair k) (v : Space C (Private k) R → ℂ) :
    expose C (Private k) S l (B.ordered A c d mask D (units k S) v) =
      B.ordered A c d mask D (withUnit S l) v := by
  rw [ordered, ordered, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  funext ⟨a,h,y⟩
  simp only [expose, LinearMap.coe_mk, AddHom.coe_mk, touch_corners,
    Fintype.sum_prod_type, Geometry.closing_corner, units_corner]

theorem ordered_units_rev [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hv : v ∈ sector C R (b.before 0)) :
    ∑ l, weight (B.ordered A c d mask D (withUnit S l) v) ≤
      1024 * (n : ℝ)^2 * (k : ℝ)⁻¹ * weight v := by
  have h := ordered_bound_rev hkn hB hA hBA hcd mask hD (units_bound k S) (by positivity) hv
  rw [weight_expose] at h
  simp only [expose_ordered_rev] at h
  refine h.trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

end Location
end QuantumSwitch.Accuracy.Lower.Frame
