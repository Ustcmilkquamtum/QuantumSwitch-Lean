import Accuracy.Optimal.Precision.SlotScale

/-! # Paying the single omitted derivative and the compressed full row -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace FirstMark
variable {k q : ℕ}
def amount (F H T : ℝ) := 1 + (16*F^2*H*T + 4*F^2 + 4*F^2*T)

theorem amount_one {F H T : ℝ} (hH : 1 ≤ H) (hT : 1 ≤ T) : 1 ≤ amount F H T :=
  le_add_of_nonneg_right (by positivity)

theorem scalar {F H T : ℝ} (_hH : 1 ≤ H) (hT : 1 ≤ T) (s : SlotScale q k) :
    F^2/k * (2*(2*(H*k*load q k * (4*(q*(T*k)))+1) + q*(2*k*(T*k)))) ≤
      amount F H T * q*k*load q k := by
  have hk := s.pos
  have hL := s.pos_load
  have hx := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le s.slots s.base) s.one
  calc
    _ = 16*F^2*H*T * ((q:ℝ)*k*load q k) + 4*F^2/k + 4*F^2*T * ((q:ℝ)*k) := by
      field_simp
      ring
    _ ≤ 16*F^2*H*T * ((q:ℝ)*k*load q k) + 4*F^2 * ((q:ℝ)*k*load q k) +
        4*F^2*T * ((q:ℝ)*k*load q k) := by
      exact add_le_add (add_le_add le_rfl ((div_le_self (by positivity) s.base).trans
        (le_mul_of_one_le_right (by positivity) hx))) (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) s.one) (by positivity))
    _ ≤ _ := by
      unfold amount
      linarith only [hx]


end FirstMark

end QuantumSwitch.Accuracy.Optimal.Precision
