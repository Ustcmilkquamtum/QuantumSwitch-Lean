import Accuracy.Blocks.Transition

/-! # Radial bounds for the actual returned qubit -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T J : Register} (g : Q ≃ T) {S : Type} [DecidableEq S] {a : S → Bool}
  {Ω : Finset S} {c : Machine S T Ω} {D : Events T J} {s t : Fin 2} {ε : ℝ} {q : ℕ}

theorem observed_degree (d : Routes a c J D) (hn : num a Ω ≤ q)
    (i : Columns (memory D) (fun j => (chosen D j).path.m)) :
    Degree q (amplitude (observed g D s) i) :=
  amplitude_degree _ (decode_poly g (emitted_poly _ _ _ _))
    (fun j => (Nat.le_add_left _ _).trans ((d.length j).trans hn)) i

set_option maxHeartbeats 450000 in
theorem observed_radial (d : Routes a c J D) (hn : num a Ω ≤ q) (hc : Consecutive a c)
    (h : Simulates a c s ε) (hne : s ≠ t) (hε : 0 ≤ ε) (he : ε ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let w := startMass a c (basis g) s
    let f := transition (observed g D s (survival z) (decay z))
    loss z * (w - q * loss z) - 50 * Real.sqrt ε ≤ f ∧
      f ≤ loss z * w + 50 * Real.sqrt ε := by
  have hh (j : Picks D) : hidden (observed g D s (survival z) (decay z) j) =
      hidden (emitted (basis g) (g 0) D s (survival z) (decay z) j) :=
    decode_hidden g _ j
  have ht := decay_tp hz
  have ha := channel_run (basis g) (g 0) _ _ ht
  have hw := d.weight_le (basis g) _ _ ha s
  refine radial hz hε he (fun _ hu => observed_test g d hc h ht hu) ?_ hw ?_ ?_
  · simp only [hh]
    exact emitted_weight (basis g) (g 0) d ht
  · simp only [hh]
    exact (emitted_count (basis g) (g 0) d ht (loss_nonneg hz) (decay_bound hz)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (loss_nonneg hz))
  · simp only [hh]
    exact emitted_decoupled (basis g) (g 0) d h hne hε he ht

end QuantumSwitch.Accuracy.Blocks
