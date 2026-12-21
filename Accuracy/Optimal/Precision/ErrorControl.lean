import Accuracy.Optimal.Precision.ExchangeBound

/-!
# Error estimates for the two output replacements

The first replacement uses the forward row on an unchanged vector.
For the second replacement the adjoint row is applied to the vector
already substituted. The endpoint exchange sends this row to the
reverse ordered array.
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

open Film Target

variable {X : Type} [Fintype X] [NeZero k]

namespace Film

variable {ε a : ℝ} {x y u v : Film k K X}

theorem small_pair (he : ε * a ≤ 1/524288) (hx : x.mass ≤ 16*ε)
    (hy : y.mass ≤ a) : ‖x.duet y‖ ≤ 1/128 := by
  have hb := (x.duet_sq y).trans (mul_le_mul hx hy y.mass_nonneg
    (x.mass_nonneg.trans hx))
  nlinarith

theorem small_adjoint_pair (he : ε * a ≤ 1/524288) (hx : x.mass ≤ a)
    (hy : y.mass ≤ 16*ε) : ‖x.duet y‖ ≤ 1/128 := by
  rw [duet_flip,RCLike.norm_conj]
  exact small_pair he hy hx

theorem small_difference (M : CMatrix X) (he : ε * a ≤ 1/524288)
    (hx : (x-u).mass ≤ 16*ε) (hy : (y-v).mass ≤ 16*ε)
    (hv : (act M v).mass ≤ a) (ht : (act Mᴴ x).mass ≤ a) :
    ‖x.duet (act M y) - u.duet (act M v)‖ ≤ 1/64 := by
  have hd : x.duet (act M y) - u.duet (act M v) =
      (x-u).duet (act M v) + (act Mᴴ x).duet (y-v) := by
    rw [duet_sub_left,← duet_act,map_sub,duet_sub_right]
    ring
  rw [hd]
  exact (norm_add_le _ _).trans ((add_le_add (small_pair he hx hv)
    (small_adjoint_pair he ht hy)).trans (by norm_num))

theorem mass_sub_symm (x y : Film k K X) : (x-y).mass = (y-x).mass := by
  unfold mass
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  simp only [ContinuousMap.sub_apply,weight,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (norm_sub_rev _ _)

theorem masked_pair [DecidableEq X] (M : CMatrix X) (hm : Mᴴ = M)
    (hx : act M x = x) : x.duet y = x.duet (act M y) := by
  rw [duet_act,hm,hx]

end Film

namespace Target

variable [DecidableEq X] (a : Tag K) (b c : Bit) (D : CMatrix X) (x : Output k K X)

theorem fix_project (h : latent D x = x) :
    latent D (project a b c x) = project a b c x := by
  rw [← project_latent,h]

theorem fix_residual (h : latent D x = x) :
    latent D (x-project a b c x) = x-project a b c x := by
  rw [map_sub,h,fix_project a b c D x h]

end Target

end QuantumSwitch.Accuracy.Optimal.Precision
