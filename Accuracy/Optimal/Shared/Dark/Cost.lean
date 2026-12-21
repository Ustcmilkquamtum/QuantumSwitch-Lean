import Accuracy.Optimal.Shared.Dark.Second
import Accuracy.Optimal.Shared.Dark.Space
import Accuracy.Optimal.Shared.Dark.Motion

/-! # A uniform second moment after arbitrary private isometries -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame
open Precision Precision.World

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n : ℕ} {X : Type} [Fintype X] (C : Precision.Circuit k K n)
open Precision.Film

variable [NeZero k] [NeZero K]
  (G : Geometry k) (O : Angles k K) (c d : Bit) (p : Trial K)

theorem expand_back (w : World k K) :
    expand C p (∑ m, back C G O c d m w) =
      second C (input k p) (base G O w)
        (step G O w c d) (fun s m => step G O w d c s m.swap) (step G O w d d) := by
  have he (m : Pair k) : back C G O c d m w =
      ∑ s, ∑ t, Precision.physical C
        (update (once G O c d m s w) t (mate G O c d m s w t)) := rfl
  simp only [he,map_sum,expand_run]
  rfl

variable {C} (S : Capture C X)

theorem back_mass (h : c ≠ d) :
    (∑ m, backFilm G O c d m S p h).mass ≤ (4*(n : ℝ)*k)^2 := by
  apply mass_le
  intro w
  rw [ContinuousMap.sum_apply]
  change weight (∑ m, S.emit p (back C G O c d m w)) ≤ _
  rw [← map_sum,emit_eq,expand_back]
  exact second_le C (input k p) (base G O w)
    (step G O w c d) (fun s m => step G O w d c s m.swap) (step G O w d d)
    (initial_weight _ _ _) (step_row G O w c d) (step_blind G O w c d h)
    (swap_row G O w d c) (fun s m => step_blind G O w d c h.symm s m.swap)
    (step_row G O w d d)

theorem cost (h : c ≠ d) (P : CMatrix (WireOut k K × Capture.Hidden k X)) :
    let x := S.wave G O p
    (∑ m, ((x.pulse (B K) c d m).duet (act P (x.pulse (B K) c d m))).re) ≤
      4 * n * k * Real.sqrt (act P x.field).mass := by
  dsimp only
  simp only [pulse_duet G O c d _ S p h,← Complex.re_sum,← duet_sum_left]
  apply (Complex.re_le_norm _).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mass_nonneg _)]
  exact (duet_sq _ _).trans (mul_le_mul_of_nonneg_right
    (back_mass G O c d p S h) (mass_nonneg _))

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
