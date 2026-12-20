import Accuracy.Lower.Frame.Trajectory
import Accuracy.Lower.Frame.OrderedAdjoint
import Accuracy.Lower.Frame.Direction

/-!
# The horizontal derivative on the actual Bell trajectory

A direction is the corresponding column of the kernel projection.
Linearity at a single slot relates the product-rule derivative to the
simultaneous replacements in the directional estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function

variable {k n : ℕ} {C : Protocol k n}

theorem lines_update (C : Protocol k n) (F : Fills k n)
    (s : Fin n) (U : Oracle k) (h : Fin n → Private k) (a : C.env) :
    lines C (update F s U) h a = slotMap C (fun t => F t (h t)) s a (U (h s)) := by
  have he : (fun t => update F s U t (h t)) =
      update (fun t => F t (h t)) s (U (h s)) := by
    funext t
    by_cases ht : t = s <;> simp [ht]
  rw [lines, he]
  rfl

theorem trajectory_vary (C : Protocol k n) (F : Fills k n) (s : Fin n)
    (G : Geometry k) (V : Basis k) (b a c d : Bit) (P : CMatrix (Pair k)) (l : Pair k) :
    trajectory C (update F s (G.vary V c d P l)) b a =
      ∑ r, P r l • trajectory C (update F s (G.slope V c d r)) b a := by
  funext ⟨i,h,z,y⟩
  have ht (U : Oracle k) : trajectory C (update F s U) b a (i,h,z,y) =
      bell k * slotMap C (fun t => F t (h t)) s z (U (h s)) y (b,0,a,i) := by
    rw [trajectory_apply C _ _ _ i h z y, lines_update]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht,
    Geometry.vary, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace Location

def weighted (C : Protocol k n) (B A : Location k n) (b a c d : Bit)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) : State C :=
  (k : ℂ)⁻¹ • ∑ l, ∑ r, P r l • L C B A c d I false D l (delta C B A b a c d r)

variable [NeZero k]

theorem direction_eq (C : Protocol k n) (B A : Location k n) (b a c d : Bit)
    (P : CMatrix (Pair k)) (l : Pair k) :
    (motion C B A b a c d P).direction l =
      ∑ r, P r l • delta C B A b a c d r := by
  simp only [Motion.direction, motion, trajectory_vary, delta, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem weighted_eq (C : Protocol k n) (B A : Location k n) (b a c d : Bit)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    weighted C B A b a c d I P D =
      (motion C B A b a c d P).total A I (endpoint D) := by
  have he (l : Pair k) (v : State C) :
      B.ordered A c d I (withUnit (Fin k) l) (endpoint D) v =
      L C B A c d I false D l v := rfl
  simp only [weighted, Motion.total, direction_eq, he, map_sum, map_smul]

variable {B A : Location k n} {c d : Bit} {P D : CMatrix (Pair k)}

theorem weighted_bound (C : Protocol k n) (b a : Bit)
    (hk : k^2 ≤ n) (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d)
    (hp : Bound 1 P) (hd : Bound 1 D) (hz : B.G.face c d * P = 0)
    (I : Finset (Pair k)) :
    weight (weighted C B A b a c d I P D) ≤ 512^2 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4 := by
  rw [weighted_eq]
  have h := (motion C B A b a c d P).directional hk (B.fits_first A) (fits_second hBA)
    hBA hcd hp hz I (D := endpoint D) (leg_bound hd) (trajectory_mem C (B.base A) b a)
  have hw : weight (trajectory C (B.family A) b a) = 1 := trajectory_weight C (B.base A) b a
  rwa [hw,mul_one] at h

theorem weighted_zero (C : Protocol k n) (b a a' : Bit)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (hz : B.G.face c d * P = 0)
    (I : Finset (Pair k)) (D : CMatrix (Pair k)) :
    overlap (trajectory C (B.family A) b a') (weighted C B A b a c d I P D) = 0 := by
  rw [weighted_eq]
  exact (motion C B A b a c d P).causal (B.fits_first A) (fits_second hBA)
    hBA hcd hz I (endpoint D) (trajectory_mem C (B.base A) b a')

end Location
end QuantumSwitch.Accuracy.Lower.Frame
