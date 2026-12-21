import Accuracy.Optimal.Moments.Window
import Accuracy.Optimal.Moments.Counter

/-! # Doubled order gives the unweighted interference moment -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

omit [NeZero k] in
theorem mag_one {I : Type} [Fintype I] {v : I → ℂ} {b : ℝ}
    (hb : 1 ≤ b) (h : weight v ≤ b) : mag v ≤ b :=
  mag_le _ (zero_le_one.trans hb) (h.trans (le_self_pow₀ hb (by decide)))

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem endpoint_cost (u : Axes k) (hm : 0 < m) (hw : window A*m ≤ k)
    {c e : Bit} (hne : c ≠ e) {z : ℂ}
    (hz : ‖z‖ ≤ strength k (width A (load q k)) A (constantRate A))
    {v : Packed L k q P.Last} (ht : Tracks a P.run v) :
    reserve ((mix u L q).balanced c e z) v m k ≤ factor A ^ m := by
  let s := stepWidth k m (load q k)
  let B := (mix u L q).balanced c e z
  have he : (liftOp P.Last B)ᴴ = liftOp P.Last B := by rw [lift_adj,Couple.balanced_adj]
  have ha := zero_lt_one.trans_le h.large
  obtain ⟨h₂,h₁,_⟩ := order_pair h.large hw
  have hs : mag (shift u L q P.Last s *ᵥ v) ≤ Real.exp (4*A*m) := by
    apply small_mag (by positivity)
    exact (ht.records (u.shade q s)).size.ge.trans (h.reverse_weight u hm h₁)
  have ht' := (ht.records (u.shade q (-s))).quality u c e z (m+m)
  have hd : -stepWidth k (m+m) (load q k)/2 = -s := by
    unfold s stepWidth; push_cast; ring
  have hq := h.iterate u (by omega : 0 < m+m) h₂ hne hz
  rw [hd] at hq
  have hp : balanceValue (liftOp P.Last B) (m+m) (shift u L q P.Last (-s) *ᵥ v) ≤
      3*Real.exp (6*((m+m:ℕ):ℝ)) := ht'.ge.trans hq
  rw [balanceValue,even_energy he,potentialValue] at hp
  have h₃ : 1 ≤ 3*Real.exp (6*((m+m:ℕ):ℝ)) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr (by positivity))
  have hm' := mag_one h₃ (show weight (liftOp P.Last B ^(m+m) *ᵥ
    shift u L q P.Last (-s) *ᵥ v) ≤ _ by linarith [weight_nonneg (shift u L q P.Last (-s) *ᵥ v)])
  have hx := (counter v he (shift_cancel u s) (shift_comm u (-s) c e z) m).trans
    (mul_le_mul hs hm' (mag_nn _) (Real.exp_pos _).le)
  have hy := mag_one (one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (by positivity)) h₃) hx
  have hv : mag v ≤ 1 := by
    apply mag_one le_rfl
    rw [← ht.size]
    exact mean_weight_le _ fun V => (D.weight_eq V (Fin.last q)).le.trans h.normalized
  refine le_trans ?_ (factor_cost h.large hm)
  unfold reserve
  change mag v + mag (liftOp P.Last B ^m *ᵥ v) + _ ≤ _
  linarith only [hy,hv,show Real.exp (-(k:ℝ)) ≤ 1 from Real.exp_le_one_iff.mpr (by simp)]

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
