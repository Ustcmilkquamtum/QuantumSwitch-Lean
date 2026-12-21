import Accuracy.Optimal.Moments.Wick
import Accuracy.Optimal.Moments.Flow
import QuantumSwitch.Gaussian.NetMean

/-!
# Ordered column moments from a ball of matrix shears

We integrate the homogeneous Cauchy estimate against the full operator
norm moment, without conditioning on a spectral norm cutoff.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Column

open Matrix QIT MeasureTheory Lower Lower.Frame Gaussian
open scoped Matrix.Norms.L2Operator
variable {k n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
  (A : Fin k × Fin k → CMatrix X) {T M : ℝ} (v : X → ℂ)

def Shears (T M : ℝ) : Prop :=
  ∀ z : Fin k × Fin k → ℂ, ∃ F : ℂ → CMatrix X, Flow F (random A z) ∧
    ∀ t : ℂ, T * (‖t‖ * ‖array z‖)^2 ≤ 1 → weight (F t *ᵥ v) ≤ M

theorem scaled_cauchy (ht : 0 < T) (hm : 0 ≤ M) (hb : Shears A v T M)
    (hn : 0 < n) (z : Fin k × Fin k → ℂ) :
    weight (random A z ^ n *ᵥ v) ≤
      ((n.factorial : ℝ)^2 * M * T^n) * ‖array z‖^(2*n) := by
  by_cases hz : ‖array z‖ = 0
  · have he : z = 0 := funext fun p => congrArg (fun m => m p.1 p.2) (norm_eq_zero.mp hz)
    rw [hz,zero_pow (by omega : 2*n ≠ 0),mul_zero,he]
    simp [random,zero_pow hn.ne']
  obtain ⟨F,hF,hb⟩ := hb z
  let R := (Real.sqrt T * ‖array z‖)⁻¹
  have hz' : 0 < ‖array z‖ := (norm_nonneg _).lt_of_ne (Ne.symm hz)
  have hr : 0 < R := by unfold R; positivity
  refine (hF.cauchy n v hr hm (fun t ht' => hb t ?_)).trans_eq ?_
  · rw [ht']
    unfold R
    rw [mul_inv, mul_assoc,inv_mul_cancel₀ hz,mul_one,inv_pow,Real.sq_sqrt ht.le,
      mul_inv_cancel₀ ht.ne']
  unfold R
  rw [inv_pow,div_inv_eq_mul,mul_pow,pow_mul,Real.sq_sqrt ht.le]
  ring

theorem mass_le (ht : 0 < T) (hm : 0 ≤ M) (hb : Shears A v T M)
    (hc : ∀ i j, Commute (A i) (A j)) (hn : 0 < n) :
    mass A n v ≤ (4 * (n : ℝ)^2 * T)^n * (9^(4*k) * M) := by
  obtain ⟨hi,he⟩ := Gaussian.op_moment (Fin k) (Fin k) hn
  simp only [Fintype.card_fin] at he
  have h := integral_mono (random_integrable A v n) (hi.const_mul _)
    (scaled_cauchy A v ht hm hb hn)
  rw [wick A hc,integral_const_mul] at h
  have hf : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  apply le_of_mul_le_mul_left _ (show 0 < (n.factorial : ℝ) by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have hz := pow_le_pow_left₀ (by positivity) hf 2
  rw [show 4*k = 2*k+2*k by omega,pow_add]
  calc
    _ ≤ (((n : ℝ)^n)^2 * M * T^n) * (4^n * (9^(2*k) * (9^(2*k) * (n.factorial:ℝ)))) := by
      gcongr
    _ = _ := by ring

end QuantumSwitch.Accuracy.Optimal.Moments.Column
