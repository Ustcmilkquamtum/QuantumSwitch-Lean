import Accuracy.Optimal.Precision.Program.Witness
import Accuracy.Optimal.Shared.ProgramRows

/-!
# Polynomiality on arbitrary complex matrices

The algebraic extension replaces only the star emission in B. In
particular there are no conjugates of the variable in the witness.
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

open Transcript World PhysicalPlan
variable [NeZero k] [NeZero K]

omit [NeZero k] [NeZero K] in
theorem poly_core (F : Frames k K) (r : Raw k) (y : Port k K) (x : Code k K) :
    Algebraic (fun V => freshCore F V r y x) := by
  cases r with
  | inl r => exact Algebraic.const _
  | inr r =>
    simp only [freshCore,Sum.elim_inr,Matrix.of_apply,starPart]
    refine (Algebraic.const _).mul ?_
    by_cases h : x.2.1 = 0
    · simp only [h,ite_true]
      exact Algebraic.const _
    · simp only [ite_eq_right h,embed,columnM]
      split <;> first | exact Algebraic.const _ | exact Algebraic.entry _ _

theorem poly_box (F : Frames k K) (r : Env k K) (y x : Port k K) :
    Algebraic (fun V => freshBox F V r y x) := by
  simp only [freshBox,install,Matrix.mul_one,Matrix.mul_apply]
  exact Algebraic.sum _ fun i => (poly_core F _ _ i).mul (Algebraic.const _)

theorem poly_second {X Y : Register} (P : Round (Device k K) X Y) (F : Frames k K)
    (r : Env k K) (y : Y) (x : P.firstWire) :
    Algebraic (fun V => P.secondCall (freshBox F V) r y x) := by
  simp only [Round.secondCall,Matrix.mul_apply,Matrix.kroneckerMap_apply]
  exact Algebraic.sum _ fun i => (Algebraic.const _).mul
    (Algebraic.sum _ fun j => ((poly_box F _ _ _).mul (Algebraic.const _)).mul (Algebraic.const _))

theorem poly_step {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d) (F : Frames k K) (s : Fin q)
    (y : L.live s.succ) (x : L.mid s) :
    Algebraic (fun V => L.second (freshBox F V) s y x) := by
  simp only [PhysicalPlan.second,rollout_at]
  exact (Algebraic.const _).mul (Algebraic.sum _ fun i =>
    (poly_second (L.deck.gate s) F _ _ _).mul (Algebraic.const _))

omit [NeZero k] in
theorem poly_vec {X Y : Type} [Fintype X] {D : CMatrix (Data k) → Matrix Y X ℂ}
    {v : CMatrix (Data k) → X → ℂ} (hD : ∀ i j, Algebraic (fun U => D U i j))
    (hv : ∀ i, Algebraic (fun U => v U i)) (y : Y) :
    Algebraic (fun U => (D U *ᵥ v U) y) :=
  Algebraic.sum _ fun j => (hD y j).mul (hv j)

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (p : Trial K) (s : Fin q) (e : Bit)

theorem poly_prefix (t : Fin (q+1)) (i : (S.staged C a).live t) :
    Algebraic (fun U => priorRun S C a F p U t i) := by
  induction t using Fin.induction with
  | zero => exact Algebraic.const _
  | succ t ih =>
    simp only [priorRun_step]
    exact poly_vec (poly_step (S.staged C a) F t)
      (poly_vec (D := fun _ => (S.law C a F).A t) (fun _ _ => Algebraic.const _) ih) i

theorem poly_witness (z : IndexAt S C a s) (x : Fin k) :
    Algebraic (fun U => witness S C a F p s e z U x) :=
  poly_vec (D := fun _ => (insert k e)ᴴ) (v := fun U => piece (through S C a F p s U) z)
    (fun _ _ => Algebraic.const _) (fun j => poly_vec
      (D := fun _ => (S.law C a F).A s) (fun _ _ => Algebraic.const _)
      (poly_prefix S C a F p s.castSucc) (arrange _ _ _ _ (z,j))) x


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
