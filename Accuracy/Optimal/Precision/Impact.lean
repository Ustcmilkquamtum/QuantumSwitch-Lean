import Accuracy.Optimal.Precision.Calibrated

/-!
# A common frame average of the chosen-test response
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open MeasureTheory

variable [NeZero k] [NeZero K] {q R : ℕ}

namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q))

def impact (a : Tag K) := ∫ w, S.response C (World.frames w) a ∂World.law k K

theorem oriented_continuous (a : Tag K) (c : Bit) (e : Trace C) (i : Pair k) :
    Continuous (fun w => S.oriented C (World.frames w) a c (e,i)) := by
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    (World.cont_decode C S.G S.O (0,0) 0 c 3 none e j)

theorem stored_continuous (a : Tag K) (c : Bit) :
    Continuous (fun w => (S.campaign a).store (S.start a) (S.oriented C (World.frames w) a c)) := by
  apply continuous_pi
  rintro ⟨t,m,e,p⟩
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (S.oriented_continuous C a c (i,e) p)

theorem integrable_response (a : Tag K) :
    Integrable (fun w => S.response C (World.frames w) a) (World.law k K) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold response probe
  apply continuous_pairing (S.stored_continuous C a 0)
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    ((continuous_apply j).comp (S.stored_continuous C a 1))

theorem impact_average :
    Prior.average C S.O S.G = ((K:ℂ)^2)⁻¹ * ∑ a, S.impact C a := by
  rw [Prior.average]
  simp_rw [S.normalized C]
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => S.integrable_response C a)]
  rfl

theorem average_bound {B : ℝ} (h : ∀ a, ‖S.impact C a‖ ≤ B) :
    ‖Prior.average C S.O S.G‖ ≤ B := by
  rw [impact_average S C,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  have hk : 0 < (K : ℝ) := by exact_mod_cast NeZero.pos K
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ => h a)).trans (le_of_eq ?_))
  simp [Tag,sq]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
