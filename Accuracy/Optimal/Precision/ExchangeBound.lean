import Accuracy.Optimal.Precision.Exchange

/-!
# Bound the exchanged BA strip by the reverse ordered row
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

open Capture Film

namespace Marks

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

theorem exchange_self (k : ℕ) : (exchange k X)ᴴ = exchange k X := by
  ext ⟨i,x,j⟩ ⟨l,y,m⟩
  simp [Matrix.conjTranspose_apply,exchange_at,turn,apply_ite (starRingEnd ℂ),conj_bell]
  split_ifs <;> grind

theorem exchange_sq (k : ℕ) :
    exchange k X * exchange k X = (2:ℂ)⁻¹ • (1 : CMatrix (Fin k × Hidden k X)) := by
  have he (u v : Fin k × Hidden k X) := exchange_pull (1 : CMatrix (Fin k × Hidden k X)) u v
  ext u v
  rw [exchange_self,Matrix.mul_one] at he
  rw [he,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.one_apply]
  have ht : turn u = turn v ↔ u = v :=
    ⟨fun h => congrArg turn h, fun h => by rw [h]⟩
  simp only [ht]

theorem exchange_commute (D : Marks k q X) :
    MarkArray.endpoint D.ordered * exchange k X =
      exchange k X * MarkArray.endpoint D.reverse := by
  have h := congrArg (exchange k X * ·) (exchange_pair D)
  rw [exchange_self,← Matrix.mul_assoc,← Matrix.mul_assoc,exchange_sq,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul] at h
  exact (smul_right_injective _ (show (2:ℂ)⁻¹ ≠ 0 by norm_num)) h

theorem exchange_mass [NeZero k] (x : Film k K (Fin k × Hidden k X)) :
    (act (exchange k X) x).mass ≤ x.mass := by
  have h : ((act (exchange k X) x).mass : ℂ) = (2:ℂ)⁻¹ * x.mass := by
    rw [← duet_self,duet_act,compose,exchange_self,exchange_sq,act_scale,duet_smul_left,
      map_inv₀,map_ofNat]
    have he : act (1 : CMatrix (Fin k × Hidden k X)) x = x := by
      apply ContinuousMap.ext; intro w; rw [act_at,Matrix.one_mulVec]
    rw [he,duet_self]
  have hr := congrArg Complex.re h
  norm_num at hr
  linarith [mass_nonneg x]

theorem exchange_row [NeZero k] (D : Marks k q X) (x : Film k K (Fin k × Hidden k X)) :
    (act (MarkArray.endpoint D.ordered) (act (exchange k X) x)).mass ≤
      (act (MarkArray.endpoint D.reverse) x).mass := by
  rw [compose,exchange_commute,← compose]
  exact exchange_mass _

end Marks

end QuantumSwitch.Accuracy.Optimal.Precision
