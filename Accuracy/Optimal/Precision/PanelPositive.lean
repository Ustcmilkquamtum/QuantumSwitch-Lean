import Accuracy.Optimal.Precision.PieceSum
import Accuracy.Optimal.Precision.Bill

/-! # Positivity of each released coordinate test -/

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

variable (onA : Bool) (b : Bit) (v : Fin k → S.Evidence C a → ℂ)
    (u : S.Evidence C a → ℂ)

theorem grpLine_value :
    testLine (S.grpLine C a onA s e b) v =
      weight (∑ y, S.grpLine C a onA s e b 0 y *ᵥ v y) :=
  testLine_gram _ (S.grpLine_cross C a e s onA b 0) v

theorem grpLine_nonneg : 0 ≤ testLine (S.grpLine C a onA s e b) v := by
  rw [grpLine_value]
  exact weight_nonneg _

theorem grpLine_small :
    testLine (S.grpLine C a onA s e b) v ≤ k * ∑ y, weight (v y) := by
  rw [grpLine_value]
  refine (weight_sum_le _ _).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  rw [weight_form,grpLine_cross]
  exact testReal_bound (S.grpLine_adj C a e s onA b y y)
    (by simpa only [grpLine_adj] using S.grpLine_cross C a e s onA b y y y) _

theorem panel_value :
    testLine (S.panel C a onA b s) v = ∑ g, testLine (S.grpLine C a onA s g b) v := by
  rw [← testLine_sum]
  congr 1
  funext y z
  exact S.grpLine_sum C a s onA b y z

theorem panel_nonneg : 0 ≤ testLine (S.panel C a onA b s) v := by
  rw [panel_value]
  exact Finset.sum_nonneg fun g _ => S.grpLine_nonneg C a g s onA b v

theorem panel_small :
    testLine (S.panel C a onA b s) v ≤ 2 * k * ∑ y, weight (v y) := by
  rw [panel_value]
  refine (Finset.sum_le_sum (fun g _ => S.grpLine_small C a g s onA b v)).trans ?_
  simp [Bit,add_mul,two_mul]

theorem grpLine_le :
    testLine (S.grpLine C a onA s e b) v ≤ testLine (S.panel C a onA b s) v := by
  rw [panel_value]
  exact Finset.single_le_sum (fun g _ => S.grpLine_nonneg C a g s onA b v)
    (Finset.mem_univ e)

theorem grpREF_nonneg : 0 ≤ testReal (S.grpREF C a onA s e 1) u := by
  let N := fun y => S.piece C a onA s e e 1 (columnUnit (0,y)) (columnUnit (0,y))
  have hh (y z) : (N y)ᴴ * N z =
      S.piece C a onA s e e 1 (columnUnit (y,z)) (columnUnit (y,z)) :=
    S.grpRef_cross C a e s onA 0 y z
  have he := testReal_gram N u
  simp only [hh] at he
  rw [grpREF,he]
  exact weight_nonneg _

theorem ref_nonneg : 0 ≤ testReal (S.rPanel C a onA s) u := by
  rw [rPanel_groups,testReal_sum]
  exact Finset.sum_nonneg (fun g _ => S.grpREF_nonneg C a g s onA u)

theorem grpREF_le :
    testReal (S.grpREF C a onA s e 1) u ≤ testReal (S.rPanel C a onA s) u := by
  rw [rPanel_groups,testReal_sum]
  exact Finset.single_le_sum (fun g _ => S.grpREF_nonneg C a g s onA u)
    (Finset.mem_univ e)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
