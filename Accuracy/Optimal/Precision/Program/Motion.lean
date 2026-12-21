import Accuracy.Optimal.Precision.Program.DeviceMotion
import Accuracy.Optimal.Precision.Program.Witness

/-! # Product rule along the live prefix of the adaptive plan -/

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

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K] {c e : Bit} {l : Pair k}

omit [NeZero K] in
theorem motion_vec {X Y : Type} [Fintype X] {D A B : World k K → Matrix Y X ℂ}
    {v u z : World k K → X → ℂ}
    (hD : ∀ i j, Motion (U K) c e l (fun x => D x i j)
      (fun x => A x i j) (fun x => B x i j))
    (hv : ∀ i, Motion (U K) c e l (fun x => v x i) (fun x => u x i) (fun x => z x i)) (j : Y) :
    Motion (U K) c e l (fun x => (D x *ᵥ v x) j)
      (fun x => (A x *ᵥ v x + D x *ᵥ u x) j)
      (fun x => (B x *ᵥ v x + D x *ᵥ z x) j) := by
  simpa only [Matrix.mulVec,dotProduct,Pi.add_apply,Finset.sum_add_distrib] using
    Motion.sum Finset.univ (fun i _ => (hD j i).mul (hv i))

omit [NeZero K] in
theorem stationary_vec {X Y : Type} [Fintype X] {D : World k K → Matrix Y X ℂ}
    {v u z : World k K → X → ℂ}
    (hD : ∀ i j, Motion (U K) c e l (fun x => D x i j) (fun _ => 0) (fun _ => 0))
    (hv : ∀ i, Motion (U K) c e l (fun x => v x i) (fun x => u x i) (fun x => z x i)) (j : Y) :
    Motion (U K) c e l (fun x => (D x *ᵥ v x) j)
      (fun x => (D x *ᵥ u x) j) (fun x => (D x *ᵥ z x) j) := by
  simpa only [Matrix.zero_mulVec,zero_add] using
    motion_vec (A := fun _ => 0) (B := fun _ => 0) hD hv j

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (p : Trial K) (s : Fin q) (c e : Bit) (l : Pair k)

abbrev ordinary (t : Fin (q+1)) : (S.staged C a).live t → ℂ :=
  (S.law C a F).run (S.law C a F).A (S.law C a F).B
    ((S.staged C a).seed ((S.staged C a).start p)) t

abbrev variation (t : Fin (q+1)) : (S.staged C a).live t → ℂ :=
  tangent (S.law C a F) ((S.staged C a).second (dB (U K) F c e l))
    ((S.staged C a).seed ((S.staged C a).start p)) t

abbrev actual : (S.staged C a).mid s → ℂ :=
  (S.law C a F).A s *ᵥ ordinary S C a F p s.castSucc

abbrev changeAt : (S.staged C a).mid s → ℂ :=
  (S.law C a F).A s *ᵥ variation S C a F p c e l s.castSucc

theorem ordinary_step (i : Fin q) :
    ordinary S C a F p i.succ = (S.staged C a).second (boxB F) i *ᵥ
      actual S C a F p i :=
  (S.law C a F).run_step (S.law C a F).A (S.law C a F).B
    ((S.staged C a).seed ((S.staged C a).start p)) i

theorem variation_step (i : Fin q) :
    variation S C a F p c e l i.succ =
      (S.staged C a).second (dB (U K) F c e l) i *ᵥ actual S C a F p i +
      (S.staged C a).second (boxB F) i *ᵥ changeAt S C a F p i c e l :=
  tangent_step (S.law C a F) ((S.staged C a).second (dB (U K) F c e l))
    ((S.staged C a).seed ((S.staged C a).start p)) i

theorem motion_prefix (t : Fin (q+1)) (j : (S.staged C a).live t) :
    Motion (U K) c e l (fun x => ordinary S C a (frames x) p t j)
      (fun x => variation S C a (frames x) p c e l t j)
      (fun x => variation S C a (frames x) p e c l.swap t j) := by
  induction t using Fin.induction with
  | zero => exact Motion.const _ _ _ _ _
  | succ i ih =>
    simp only [ordinary_step,variation_step]
    exact motion_vec (motion_second c e l (S.staged C a) i)
      (stationary_vec (motion_first S.G S.O c e l (S.staged C a) i) ih) j

theorem motion_actual (j : (S.staged C a).mid s) :
    Motion (U K) c e l (fun x => actual S C a (frames x) p s j)
      (fun x => changeAt S C a (frames x) p s c e l j)
      (fun x => changeAt S C a (frames x) p s e c l.swap j) :=
  stationary_vec (motion_first S.G S.O c e l (S.staged C a) s)
    (motion_prefix S C a p c e l s.castSucc) j

theorem actual_eq (V : Basis k) :
    actual S C a (renew F V) p s = through S C a F p s V.val := by
  have he : actual S C a (renew F V) p s =
      through S C a (renew F V) p s (renew F V).U.val := by
    unfold actual ordinary through priorRun
    rw [freshBox_unit]
    rfl
  exact he.trans (through_replace S C a F p s V.val V)

theorem actual_output :
    S.state C a F p = (S.law C a F).between s *ᵥ actual S C a F p s := by
  rw [Setting.state,Setting.capture,(S.staged C a).ordinary S.G S.O F p]
  exact before_B (S.law C a F) _ s

theorem change_output :
    S.uDerivative C a F c e l (Finset.Iio s) (S.state C a F p) =
      (S.law C a F).between s *ᵥ changeAt S C a F p s c e l := by
  rw [Setting.state,Setting.capture,(S.staged C a).ordinary S.G S.O F p]
  exact (transport_mid (S.law C a F) ((S.staged C a).second (dB (U K) F c e l)) _ s).symm


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
