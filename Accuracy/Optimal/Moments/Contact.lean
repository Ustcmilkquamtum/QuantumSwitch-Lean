import Accuracy.Optimal.Moments.DressDiff
import Accuracy.Optimal.Moments.LaneForm

/-! # Contraction of the diagonal contact term before integration -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b t : ℝ}

variable {C : Couple k H} {c e : Bit} {l : ℕ} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

def foldAgainst (R : WordAct (Data k) H) (c e : Bit)
    (F : Fin k → Fin k → CMatrix (X × H)) :=
  ∑ i, ∑ j, F i j * liftOp X (R.unit (c,i) (e,j))

theorem contact (C : Couple k H) (M : CMatrix (Data k) → CMatrix H)
    (E : CMatrix (Data k) → CMatrix X) (c e : Bit) (m n : ℕ) (K : CMatrix (Data k)) :
    let T := (C.side false).column X c e
    foldAgainst (C.side false) c e (fun i j => markedDiff C c e m n M E i j K) =
      (m:ℂ) • (Tᴴ * (rawMoment C c e (m-1) n M (decorate c E) K * T)) +
      rawMoment C c e m n M E K * liftOp X (C.paired c e) := by
  dsimp only
  have ht := (C.side false).contracted K c e (E K) (dressed C c e (m-1) n M K)
  have hr : ((C.side false).column X c e)ᴴ *
      (rawMoment C c e (m-1) n M (decorate c E) K * (C.side false).column X c e) =
      ∑ i, ∑ j, liftOp X ((C.side false).glint c e K i j) *
        rawMoment C c e (m-1) n M E K * liftOp X ((C.side false).unit (c,i) (e,j)) := ht
  rw [hr,C.paired_side true]
  simp only [foldAgainst,markedDiff,Matrix.add_mul,Matrix.smul_mul,Finset.sum_add_distrib,
    Finset.smul_sum,lift_sum,lift_mul,Matrix.mul_sum,Matrix.mul_assoc,Bool.not_true]

theorem fold_mean (R : WordAct (Data k) H) (c e : Bit)
    (F : Fin k → Fin k → CMatrix (Data k) → CMatrix (X × H)) (h : ∀ i j, PolyK (F i j)) :
    MeanK (fun K => foldAgainst R c e (fun i j => F i j K)) =
      foldAgainst R c e (fun i j => MeanK (F i j)) := by
  let T := fun i j => liftOp X (R.unit (c,i) (e,j))
  have hp (i j) : PolyK (fun K => F i j K * T i j) := (h i j).mul (PolyK.const _)
  unfold foldAgainst
  rw [meanK_sum (fun i => PolyK.sum (hp i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [meanK_sum (hp i)]
  exact Finset.sum_congr rfl fun j _ => meanK_right (h i j) _

end QuantumSwitch.Accuracy.Optimal.Moments
