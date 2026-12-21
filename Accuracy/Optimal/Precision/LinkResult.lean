import Accuracy.Optimal.Precision.Connection.Difference
import Accuracy.Optimal.Precision.Connection.Budget

/-! # Charge all link corrections before restricting to a chronological prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000


open Connection Shared World Film

theorem link_rows_price (K : ℕ) [NeZero K] {B : ℝ} (_hB : 1 ≤ B) :
    LinkRowsPrice K B := by
  obtain ⟨A,hA,hlink⟩ := Shared.link_cost K
  refine ⟨allowance A ‖fee K B‖, le_add_of_nonneg_right (by positivity), 2, ?_⟩
  intro k q R _ _ S hB hs C a p I c e hc
  subst B
  have one (s : Fin q) : CostsAtMost (fun w => weight (sliceWave S C a c e s p w))
      (A * (q * price q k / k)^2) := by
    apply CostsAtMost.of_integral (sliceWave S C a c e s p).integrable_weight
    have h := hlink k q (price q k) (price_pos hs.size.load).le C _ _ (S.capture C a)
      p S.G S.O hs.allowed c e hc (stack (recover S C a e s))
    have ht : (act (stack (recover S C a e s)) (S.packet C a p).field).mass ≤ 1 := by
      refine (act_mass (contraction S C a e s) _).trans ?_
      rw [one_mul]
      exact mass_le fun w => (S.state_mass C a (frames w) p).le
    exact h.trans (mul_le_of_le_one_right (by positivity) ht)
  have hsum := CostsAtMost.sum_const I
    (x := fun s w => weight (sliceWave S C a c e s p w)) (fun s _ => one s)
  have h := (hsum.mul (by positivity : 0 ≤ ‖fee K S.B‖^2/k)).mul (Nat.cast_nonneg I.card)
  exact (h.mono (budget hs.size hA _ I)).reduce (whole S C a c e p I)

end QuantumSwitch.Accuracy.Optimal.Precision
