import Accuracy.Optimal.Precision.Program.History
import Accuracy.Optimal.Precision.Program.View
import Accuracy.Optimal.Precision.Program.Reference

/-!
# The polynomial witness at a given A position

The scalar accounting keeps all spectator indices, including the
coherent work register and the helper basis index.
-/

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

theorem piece_diag {n : ℕ} {Y M : Register} (d : M → ℝ)
    (v : Boundary k (n+1) n Y M → ℂ) (z : Scene k n Y M) :
    piece (lift (Transcript k (n+1) n) Y (M := M)
      (Matrix.diagonal (fun m => (d m : ℂ))) *ᵥ v) z =
      (d z.2.2.2 • (1 : CMatrix (Face k))) *ᵥ piece v z := by
  apply piece_mat _ (fun t => d t.2.2.2 • (1 : CMatrix (Face k)))
  intro x y b c
  have h : (arrange k n Y M (x,b)).1 = (arrange k n Y M (y,c)).1 ↔
      x.1 = y.1 ∧ (x.2.1 = y.2.1 ∧ b.1 = c.1) ∧ b.2 = c.2 := by
    simp [arrange,and_assoc]
  simp only [lift,Matrix.kroneckerMap_apply,Matrix.one_apply,h,Matrix.diagonal_apply,
    Matrix.smul_apply,Complex.real_smul]
  rcases x with ⟨u,t,i,m⟩
  rcases y with ⟨v,w,j,n'⟩
  rcases b with ⟨r,l⟩
  rcases c with ⟨r',l'⟩
  simp only [arrange,Equiv.coe_fn_mk,Prod.mk.injEq]
  split_ifs <;> simp_all
  grind

theorem diag_test {n : ℕ} {Y M : Register} (d : M → ℝ)
    (v : Boundary k (n+1) n Y M → ℂ) :
    testReal (lift (Transcript k (n+1) n) Y (M := M)
      (Matrix.diagonal (fun m => (d m : ℂ)))) v =
        ∑ z : Scene k n Y M, d z.2.2.2 * weight (piece v z) := by
  rw [piece_test _ _ v (piece_diag d v)]
  simp only [testReal_scale,testReal_id]

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

abbrev IndexAt :=
  Scene k s.val ((S.staged C a).deck.gate s).firstWire ((S.staged C a).tapes.mid s)

def witness (z : IndexAt S C a s) (U : CMatrix (Data k)) : Fin k → ℂ :=
  (insert k e)ᴴ *ᵥ piece (through S C a F p s U) z

theorem mid_lower (g : Bit) (hw : lengthSq w = 1) :
    Matrix.diagonal (fun m : (S.staged C a).tapes.mid s =>
      (groupPenalty R (1/4) (raw S C a s m g).D w : ℂ)) ≤ mid S (Setting.select q a) g w s := by
  let E := (S.openedMid (Setting.select q a) s).epoch
  refine le_trans (le_of_eq ?_) (scalar_lower E g S.positive hw)
  refine congrArg Matrix.diagonal (funext fun m => ?_)
  exact congrArg (fun v : Survivor k => (groupPenalty R (1/4) v.D w : ℂ))
    (raw_now S C a s m g).symm

theorem priorRun_step (U : CMatrix (Data k)) (i : Fin q) :
    priorRun S C a F p U i.succ =
      (S.staged C a).second (freshBox F U) i *ᵥ
        ((S.law C a F).A i *ᵥ priorRun S C a F p U i.castSucc) :=
  (S.law C a F).run_step (S.law C a F).A ((S.staged C a).second (freshBox F U))
    ((S.staged C a).seed ((S.staged C a).start p)) i

theorem with_star (U : CMatrix (Data k)) (V : Basis k) :
    freshBox { F with U := V } U = freshBox F U := by
  unfold freshBox
  congr 1

theorem priorRun_zero (U : CMatrix (Data k)) :
    priorRun S C a F p U 0 = (S.staged C a).seed ((S.staged C a).start p) := rfl

theorem same_first (V : Basis k) :
    (S.staged C a).first (boxA S.G S.O { F with U := V }) s =
      (S.staged C a).first (boxA S.G S.O F) s :=
  congrArg (fun M => (S.staged C a).first M s) (show
    boxA S.G S.O { F with U := V } = boxA S.G S.O F by rfl)

theorem priorRun_replace (U : CMatrix (Data k)) (V : Basis k) (i : Fin (q+1)) :
    priorRun S C a { F with U := V } p U i = priorRun S C a F p U i := by
  induction i using Fin.induction with
  | zero => rw [priorRun_zero,priorRun_zero]
  | succ t ih =>
    simp only [priorRun_step,ih,with_star,Setting.law,PhysicalPlan.plan,same_first]
    rfl

theorem through_replace (U : CMatrix (Data k)) (V : Basis k) :
    through S C a { F with U := V } p s U = through S C a F p s U := by
  simp only [through,priorRun_replace,Setting.law,PhysicalPlan.plan,same_first]
  rfl

theorem witness_bound (V : Basis k) (g : Bit) (hw : lengthSq w = 1) :
    ∑ z : IndexAt S C a s, groupPenalty R (1/4) (raw S C a s z.2.2.2 g).D w *
      weight (witness S C a F p s e z (V.val * groupShift g w (1/13))) ≤
      Real.exp (2*(1/4)*R) := by
  let J : Frames k K := { F with U := V }
  let Y := ((S.staged C a).deck.gate s).firstWire
  let v := through S C a J p s (J.U.val * groupShift g w (1/13))
  have hh := testReal_mono (lift_mono (Transcript k (s.val+1) s.val) Y
    (M := (S.staged C a).tapes.mid s) (mid_lower S C a s g hw)) v
  rw [diag_test] at hh
  refine le_trans ?_ (hh.trans (cost_through S C a J p s g S.radius hw))
  have hv : v = through S C a F p s (V.val * groupShift g w (1/13)) :=
    through_replace S C a F p s _ V
  rw [hv]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (project_cost e (piece _ z)) (Real.exp_pos _).le


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
