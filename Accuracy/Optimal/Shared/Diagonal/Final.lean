import Accuracy.Optimal.Shared.Diagonal.Charge

/-! # Reference and X prices of the coincident A insertion -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (s : Fin q) (x y : Fin k)
  {P Q V W : CMatrix (Tape k q)} {H : ℝ}

theorem prices (h : S.Large) (hH : 1 ≤ H)
    (g : S.Sector C a true 0 H P Q) (g' : S.Sector C a false 1 H V W)
    (hX : S.BlockBell C a) : S.HasInsertion C a (rate K S.B H) := by
  constructor
  · intro p F c e _
    have hr (t : Fin q) (u : Fin k → S.Evidence C a → ℂ) :
        asRef S C a t u ≤ 2*k * ∑ y, weight (u y) := by
      rw [asRef,Setting.rPanel_B,Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => S.ref_small C a t false (u y)
    have ht := tested S C a F c e p Finset.univ h g hH _ (probe_ref S C a) hr _
      (one_le_mul_of_one_le_of_one_le h.size.base h.size.one)
      (fun s => ref_bill S C a F c e p s Finset.univ h g' hH)
    simp only [Finset.card_univ,Fintype.card_fin] at ht
    simp only [Setting.atRef,testRef,Fintype.sum_prod_type,pow_two,mul_assoc]
    simpa only [asRef,stack,mul_assoc] using ht
  · intro p F c e I _
    have hr (t : Fin q) (u : Fin k → S.Evidence C a → ℂ) :
        testLine (S.Bline C a 0 t) u ≤ 2*k * ∑ y, weight (u y) := by
      rw [Setting.panel_B]
      exact S.panel_small C a t false 0 u
    exact tested S C a F c e p I h g hH _ (probe_X S C a) hr _
      (le_add_of_le_of_nonneg (one_le_pow₀ h.size.base) (Nat.cast_nonneg I.card))
      (fun s => x_bill S C a F c e p s I hX hH)

end QuantumSwitch.Accuracy.Optimal.Shared.Diagonal
