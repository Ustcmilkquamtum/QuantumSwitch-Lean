import Accuracy.Lower.Past.Head

/-!
# Averaging a Bell test over a newly emitted replacement half
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Block)

variable {k n : ℕ} [NeZero k] {s : Fin n}

private theorem fixed_unit (i : I s) (u : Head k s → ℂ) (a b : Fin k) :
    weight (later k i (unitY s a b u)) =
      (k : ℝ) * (k : ℝ)⁻¹^2 *
        ∑ z : {x : Head k s // (splitXY k i).get x = (0,0)},
          ‖u ((splitXY k i).put z.val (a,b))‖^2 := by
  rw [weight,(splitXY k i).spread (0,0),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  simp [unitY_later,splitXY,setY_setX,apply_ite,mul_pow,mul_assoc]

theorem fresh_later (i : I s) (u : Head k s → ℂ) :
    (k:ℝ)⁻¹ * (∑ a, ∑ b, weight (later k i (unitY s a b u))) =
      (k:ℝ)⁻¹^2 * weight u := by
  have he (p : Frame.Pair k) := fixed_unit i u p.1 p.2
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have ht := Finset.sum_congr (rfl : (Finset.univ : Finset (Frame.Pair k)) = _) (fun p _ => he p)
  rw [← Finset.mul_sum] at ht
  conv_rhs at ht => rw [Finset.sum_comm,← (splitXY k i).spread (0,0) (fun x => ‖u x‖^2)]
  rw [Fintype.sum_prod_type] at ht
  rw [ht,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hk,one_mul]
  rfl

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
