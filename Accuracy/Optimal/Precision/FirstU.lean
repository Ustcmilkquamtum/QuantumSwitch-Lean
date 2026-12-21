import Accuracy.Optimal.Precision.OrderRows

/-!
# U derivatives before the A release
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (v : S.Evidence C a → ℂ)

def firstU (s : Fin q) :=
  (k:ℂ)⁻¹ • ∑ l, S.rowA C a c e s l *ᵥ S.uDerivative C a F c e l (Finset.Iio s) v

def firstClipped (s : Fin q) :=
  (k:ℂ)⁻¹ • ∑ l, S.rowClip C a c e s l *ᵥ S.uDerivative C a F c e l (Finset.Iio s) v

def usualU (t : Fin q) :=
  ∑ s ∈ Finset.Iic t, ∑ l, S.rowA C a c e s l *ᵥ (S.deltaU C a F c e t l *ᵥ v)

theorem pathU_split :
    S.pathU C a F c e v = (k:ℂ)⁻¹ • (∑ t, S.usualU C a F c e v t) +
      ∑ s, S.firstU C a F c e v s := by
  have h (t : Fin q) := OrderSplit.after t (fun s => ∑ l,
    S.rowA C a c e s l *ᵥ (S.deltaU C a F c e t l *ᵥ v))
  simp only [pathU,h,Finset.sum_add_distrib,smul_add,usualU]
  rw [OrderSplit.swap]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [firstU,uDerivative,Matrix.mulVec_sum,← Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem firstU_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atA s) (S.firstU C a F c e v s) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun i _ =>
    (S.rowA_mark C a F c e s i h).new (S.uDerivative_past C a F c e i _ v
      (fun r hr => timeB_earlier r s (Finset.mem_Iio.mp hr)) hv)

theorem firstClipped_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atA s) (S.firstClipped C a F c e v s) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun i _ =>
    (S.rowClip_mark C a F c e s i h).new (S.uDerivative_past C a F c e i _ v
      (fun r hr => timeB_earlier r s (Finset.mem_Iio.mp hr)) hv)

theorem project_firstU (p : Trial K) :
    S.screen C a *ᵥ S.firstU C a F c e (S.state C a F p) s =
      S.firstClipped C a F c e (S.state C a F p) s := by
  rw [firstU,firstClipped,Matrix.mulVec_smul,Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => S.rowClip_apply C a c e s l ?_
  rw [uDerivative,Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun r _ => S.fixes_B C a F r p _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
