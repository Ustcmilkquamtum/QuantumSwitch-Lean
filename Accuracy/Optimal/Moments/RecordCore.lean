import Accuracy.Optimal.Moments.Outside
import Accuracy.Optimal.Moments.Threshold

/-! # The directional cost paid above the common threshold -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexOrder MatrixOrder

variable {k n q : ℕ} {P : Chain k q}

namespace Axes
variable {X : Type} [Fintype X] [DecidableEq X] (u : Axes k)

theorem tilt_nonneg {T : ℝ} (ht : 0 < T) (v : Tape k n × X → ℂ) :
    0 ≤ u.countWeight T v := by
  exact Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (weight_nonneg _)

def excess (T : ℝ) (c e : Bit) (v : Tape k n × X → ℂ) : ℝ :=
  4*k*T*Real.exp (-(101*k))*u.countWeight T v +
    Column.mass (u.transfer n X c e) (k+1) v / (threshold * (T*k^2))^k

theorem excess_nonneg {T : ℝ} (ht : 0 < T) (c e : Bit) (v : Tape k n × X → ℂ) :
    0 ≤ u.excess T c e v := by
  have h := threshold_pos
  exact add_nonneg (mul_nonneg (by positivity) (u.tilt_nonneg ht v))
    (div_nonneg (Column.mass_nonneg _ _ _) (by positivity))

theorem mass_excess [NeZero k] {T : ℝ} (ht : 1 ≤ T) (v : Tape k n × X → ℂ)
    {c e : Bit} (h : c ≠ e) :
    Column.mass (u.transfer n X c e) 1 v ≤
      (threshold + 406)*(T*k^2)*weight v + u.excess T c e v := by
  have ht' : 0 < T := by linarith
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hp := threshold_pos
  refine (u.count_first v h k (r := threshold * (T*k^2)) (by positivity) ht (101*k)).trans ?_
  rw [add_assoc,excess]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (threshold_cost ht) (weight_nonneg _)) _

end Axes
namespace Chain

variable [NeZero k] {A : ℝ}

omit [NeZero k] in
theorem Controlled.tilt (h : P.Controlled A) (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (u : Axes k) (V : Basis k) :
    u.countWeight (A*load q k) (P.run V) ≤ Real.exp k := by
  have hp : 0 < A := by linarith
  have hl' : 0 < load q k := by linarith
  have he : 1/(A*load q k) ≤ 1/A := by
    gcongr
    exact le_mul_of_one_le_right hp.le hl
  rw [Axes.countWeight_eq]
  refine (h.count u V (by positivity) he (Fin.last q)).trans_eq ?_
  congr 1
  field_simp

theorem Controlled.excess (h : P.Controlled A) (ha : 1 ≤ A) (hl : 1 ≤ load q k)
    (K : P.Choice) (u : Axes k) (V : Basis k) {c e : Bit} (hne : c ≠ e) :
    ∑ z, u.excess (A*load q k) c e (K.measure z (P.run V)) ≤
      20*(A*load q k*k^2) / 9^(2*k) := by
  have ht : 1 ≤ A * load q k := one_le_mul_of_one_le_of_one_le ha hl
  have hp : 0 < A * load q k := by linarith
  have hw := (K.measure_tilt u hp (P.run V)).trans (h.tilt ha hl u V)
  have hm := (K.measure_mass u c e (k+1) (P.run V)).trans
    (h.mass ha hl u V (Fin.last q) hne (Nat.succ_pos k))
  simp only [Axes.excess,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
  apply (le_div_iff₀' (by positivity)).mpr
  refine le_trans ?_ (residual_cost ht)
  have hth := threshold_pos
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg (by positivity) hp.le) (by positivity)))
      (div_le_div_of_nonneg_right hm (pow_nonneg (mul_nonneg hth.le
        (mul_nonneg hp.le (sq_nonneg _))) _))) (by positivity)

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
