import Accuracy.Optimal.Directional.Procedure
import Accuracy.Optimal.Directional.Uniform
import Accuracy.Optimal.Precision.Signed.Scale

/-!
# Uniform tilt and retirement costs at all loads L ≥ 1

The small constant in the tilt depends on the calibration bound alone.
In particular the argument does not require the high-budget assumption
√k ≤ L or a dimension threshold depending on the calibration.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

variable {R : ℕ} {L t c H : ℝ}

/-- The number of helper memories times the retirement threshold. -/
def Capacity (K k R : ℕ) (c L : ℝ) : Prop :=
  (Fintype.card (Key K):ℝ) * (6 * (R:ℝ)) ≤ monitorCost K c * k * L

def slope (H : ℝ) := (8 * H)⁻¹

theorem slope_positive (h : 1 ≤ H) : 0 < slope H := by
  have hh : 0 < H := by linarith
  unfold slope
  positivity

theorem slope_le (h : 1 ≤ H) : slope H ≤ 1/2 := by
  rw [slope,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem angle_le (hL : 1 ≤ L) (h : 1 ≤ H) :
    angle k L (slope H) ≤ slope H := by
  have hl : 0 < L := by linarith
  exact mul_le_of_le_one_right (slope_positive h).le (Real.sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by linarith)))

variable [NeZero k]

theorem charge_small (h : 1 ≤ H) (ht : 0 ≤ t) (hu : t ≤ slope H) :
    chargeRate k H (gain t) ≤ 1/4 := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hh : 0 < H := by linarith
  have hg := (control_gain ht (hu.trans (slope_le h))).2
  rw [chargeRate]
  calc
    _ ≤ (2 * (slope H)^2) * 2 * (H^2 * (2/(k:ℝ))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg.trans ?_)
        (by positivity)) (by positivity)
      gcongr
    _ = 1/(8*(k:ℝ)) := by
      have hk' : 0 < (k:ℝ) := by linarith
      unfold slope
      field_simp
      ring
    _ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem cost_bound (hcap : Capacity K k R c L) (hl : 1 ≤ L) (hq : load q k ≤ L)
    (h : 1 ≤ H) (ht : 0 ≤ t) (hu : t ≤ slope H) :
    reserve K R (chargeRate k H (gain t)) + q * burn k H (gain t) ≤
      rate K c H * L * t^2 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  obtain ⟨hg,hg'⟩ := control_gain ht (hu.trans (slope_le h))
  have hm : 0 ≤ monitorCost K c := by linarith [monitorCost_ge K c]
  have hL : 0 ≤ L := zero_le_one.trans hl
  have hη : 0 ≤ chargeRate k H (gain t) := by unfold chargeRate; positivity
  have hre : reserve K R (chargeRate k H (gain t)) =
      Fintype.card (Key K) * (6 * (R:ℝ)) * chargeRate k H (gain t) := by
    unfold Double.reserve
    ring
  have he : q * burn k H (gain t) = load q k * gain t * 2 * H^2 := by
    unfold burn load
    ring
  rw [hre,he]
  refine (add_le_add (mul_le_mul_of_nonneg_right hcap hη)
    (show load q k * gain t * 2 * H^2 ≤ L * gain t * 2 * H^2 by gcongr)).trans ?_
  calc
    _ = (4*H^2*monitorCost K c+2*H^2) * L * gain t := by
      unfold chargeRate
      field_simp
      ring
    _ ≤ (4*H^2*monitorCost K c+2*H^2) * L * (2*t^2) := by gcongr
    _ ≤ _ := by unfold Double.rate; nlinarith only [mul_nonneg hL (sq_nonneg t)]

theorem ceiling_capacity (K : ℕ) (hc : 0 < c) (hL : 1 ≤ load q k) :
    Capacity K k (radius k q c) c (load q k) := by
  have hm : 1 ≤ (k:ℝ) * load q k :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (NeZero.pos k)) hL
  have hs : (radius k q c : ℝ) ≤ (4/c+1) * (k * load q k) := by
    have hl := zero_le_one.trans hL
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (k : ℝ) * load q k / c)).le.trans ?_
    rw [show 4 * k * load q k / c = 4/c * (k * load q k) by ring,add_mul,one_mul]
    exact add_le_add_right hm _
  have ht := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (Fintype.card (Key K) : ℝ) * 6 by positivity)
  rw [← mul_assoc ((Fintype.card (Key K) : ℝ) * 6) (4/c+1)] at ht
  unfold Capacity
  rw [← mul_assoc,mul_assoc (monitorCost K c)]
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hm))

variable [NeZero K] {X Y E : Register} (S : Setting k K q R) (a : Tag K)
    (P : Deck (Device k K) X Y E q) (F : Frames k K) (r : P.live 0 → ℂ)

theorem paid (hr : weight r = 1) (U : Basis k) (hL : 1 ≤ L) (hq : load q k ≤ L)
    (hcap : Capacity K k R S.c L) :
    Paid (procedure S a P F r) U (rate K S.c S.B) (angle k L (slope S.B)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  obtain ⟨ht,ht',_,hlt,_⟩ :=
    Signed.tune hk hL (slope_positive S.large) (slope_le S.large)
  have hg := (control_gain ht.le ht').1
  have hu := angle_le (k := k) hL S.large
  have ha : 0 ≤ chargeRate k S.B (gain (angle k L (slope S.B))) := by
    unfold angle chargeRate
    positivity
  have hb := charge_small (k:=k) S.large ht.le hu
  refine ⟨?_,(procedure_normalized S a P F r hr).le,⟨procedure_split S a P F r⟩⟩
  refine ⟨_,_,?_,?_,fun u v => ⟨account S a P F r hr U u v hg ha hb⟩⟩
  · unfold burn
    positivity
  refine (cost_bound hcap hL hq S.large ht.le hu).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hlt (zero_le_one.trans (large_rate _ _ _))

end QuantumSwitch.Accuracy.Optimal.Directional
