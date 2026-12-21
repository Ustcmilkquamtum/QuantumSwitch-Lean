import Accuracy.Optimal.Precision.Program.Prefix
import Accuracy.Optimal.Precision.Program.Tangent

/-! # Motion of a single chronological step when only U varies -/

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

open Transcript World PhysicalPlan Function
variable [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K) (c e : Bit) (l : Pair k)

def renew (F : Frames k K) (V : Basis k) : Frames k K := { F with U := V }

omit [NeZero k] [NeZero K] in
theorem frames_update (x : World k K) (V : Basis k) :
    frames (update x (U K) V) = renew (frames x) V := by
  simp [renew,World.frames,U]

theorem still_A (s : Fin q) (r : Env k K) (i j : Port k K) :
    Motion (U K) c e l (fun x => boxA G O (frames x) r i j)
      (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_,continuous_const,continuous_const,fun x => ?_⟩
  · simpa only [time_A] using cont_fills G O (timeA s) r i j
  · simp only [frames_update]
    exact Haar.HasD.const _ _ (boxA G O (frames x) r i j)

theorem move_second {X Y : Register} (P : Round (Device k K) X Y) (r : Env k K) (i : Y)
    (j : P.firstWire) :
    Motion (U K) c e l (fun x => P.secondCall (boxB (frames x)) r i j)
      (fun x => P.secondCall (dB (U K) (frames x) c e l) r i j)
      (fun x => P.secondCall (dB (U K) (frames x) e c l.swap) r i j) := by
  simp only [Round.secondCall,Matrix.mul_apply,Matrix.kroneckerMap_apply]
  exact Motion.sum _ fun a _ => (Motion.sum _ fun b _ =>
    ((motion_B (U K) c e l _ _ _).mul_const _).mul_const _).const_mul _

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d) (s : Fin q)

theorem motion_first (i : L.mid s) (j : L.live s.castSucc) :
    Motion (U K) c e l (fun x => L.first (boxA G O (frames x)) s i j)
      (fun _ => 0) (fun _ => 0) := by
  simp only [PhysicalPlan.first,rollout_at,Round.firstCall,Matrix.mul_apply,
    Matrix.kroneckerMap_apply]
  have hm := (Motion.sum Finset.univ fun r _ => (Motion.sum Finset.univ
    fun v : Port k K × (L.deck.gate s).R => fun _ =>
      ((still_A G O c e l s r i.2.1.1 v.1).mul_const
        ((1 : CMatrix (L.deck.gate s).R) i.2.1.2 v.2)).mul_const
          ((L.deck.gate s).U v j.2.1)).mul_const
            (L.tapes.A s (((snocA k s.val s.val) i.1).2,i.2.2) (r,j.2.2))).const_mul
              ((1 : CMatrix (Transcript k s.val s.val)) ((snocA k s.val s.val) i.1).1 j.1)
  simpa only [zero_mul,mul_zero,Finset.sum_const_zero] using hm

theorem motion_second (i : L.live s.succ) (j : L.mid s) :
    Motion (U K) c e l (fun x => L.second (boxB (frames x)) s i j)
      (fun x => L.second (dB (U K) (frames x) c e l) s i j)
      (fun x => L.second (dB (U K) (frames x) e c l.swap) s i j) := by
  simp only [PhysicalPlan.second,rollout_at]
  exact (Motion.sum _ fun r _ => (move_second c e l (L.deck.gate s) r _ _).mul_const _).const_mul _


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
