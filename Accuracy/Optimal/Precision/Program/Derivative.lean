import Accuracy.Optimal.Precision.Program.Motion
import Accuracy.Optimal.Precision.Program.Polynomial

/-! # Identifying the two-sided clipped matrix units with the Haar derivative row -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem row_sum (A B : CMatrix (Fin k)) (u : Pair k → Fin k → ℂ) :
    (∑ l, (A * columnUnit l * B) *ᵥ u l) =
      A *ᵥ fun x => ∑ y, (B *ᵥ u (x,y)) y := by
  simp only [← Matrix.mulVec_mulVec,← Matrix.mulVec_sum]
  congr 1
  funext i
  rw [Finset.sum_apply,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by
    simp [columnUnit,unitEntry,Matrix.mulVec,dotProduct,ite_and,ite_mul,
      Finset.sum_ite_irrel]

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

open Function

def extracted (z : IndexAt S C a s) (g : Bit)
    (v : (S.staged C a).mid s → ℂ) :=
  (insert k g)ᴴ *ᵥ piece v z

theorem motion_extracted (z : IndexAt S C a s) (g : Bit) (l : Pair k)
    (B : CMatrix (Fin k)) (y : Fin k) :
    Motion (U K) c e l
      (fun x => (B *ᵥ extracted S C a s z g (actual S C a (frames x) p s)) y)
      (fun x => (B *ᵥ extracted S C a s z g (changeAt S C a (frames x) p s c e l)) y)
      (fun x => (B *ᵥ extracted S C a s z g (changeAt S C a (frames x) p s e c l.swap)) y) := by
  let h (j : Face k) := motion_actual S C a p s c e l (arrange _ _ _ _ (z,j))
  simp only [extracted,Matrix.mulVec,dotProduct]
  exact Motion.sum _ fun i _ => (Motion.sum _ fun j _ =>
    (h j).const_mul ((insert k g)ᴴ i j)).const_mul (B y i)

theorem derivative_eq (x : World k K) (V : Basis k) (z : IndexAt S C a s)
    (B : CMatrix (Fin k)) (i j : Fin k) :
    Haar.D (c,i) (e,j) (fun T => (B *ᵥ witness S C a (frames x) p s e z T.val) j) V =
      (B *ᵥ extracted S C a s z e (changeAt S C a (renew (frames x) V) p s c e (i,j))) j := by
  have he := congrFun ((motion_extracted S C a p s c e z e (i,j) B j).localD x).deriv V
  simp only [frames_update,actual_eq] at he
  exact he

def filtered (z : IndexAt S C a s) (l : Pair k) : CMatrix (Fin k) :=
  cut S C a s z.2.2.2 c * columnUnit l * cut S C a s z.2.2.2 e

def changedRow (z : IndexAt S C a s) :=
  ∑ l, filtered S C a s c e z l *ᵥ extracted S C a s z e
    (changeAt S C a F p s c e l)

theorem row_eq (x : World k K) (V : Basis k) (z : IndexAt S C a s) :
    changedRow S C a (renew (frames x) V) p s c e z =
      derivativeRow c e (cut S C a s z.2.2.2 c) (cut S C a s z.2.2.2 e)
        (fun T => witness S C a (frames x) p s e z T.val) V := by
  rw [changedRow]
  unfold filtered
  rw [row_sum _ _ (fun l => extracted S C a s z e
    (changeAt S C a (renew (frames x) V) p s c e l)),derivativeRow]
  simp only [derivative_eq S C a p s c e x V z]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
