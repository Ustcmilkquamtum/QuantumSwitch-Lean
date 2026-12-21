import Accuracy.Optimal.Precision.PlanFinal
import Accuracy.Optimal.Precision.PaidSignal

/-!
# A local realization of a single physical change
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

open Moments Transcript

variable {q : ℕ}

theorem timeA_ne_timeB (s t : Fin q) : timeA s ≠ timeB t := by
  intro h
  have he : 2*s.val = 2*t.val+1 := congrArg Fin.val h
  omega

theorem timeA_injective : Injective (timeA (q := q)) := by
  intro s t h
  exact atA_inj (congrArg Fin.val h)

theorem timeB_injective : Injective (timeB (q := q)) := by
  intro s t h
  exact atB_inj (congrArg Fin.val h)

namespace PhysicalPlan

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)
  [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (p : Trial K)

theorem time_A (s : Fin q) : fills G O F (timeA s) = boxA G O F := by
  simp [fills,timeA]

theorem time_B (s : Fin q) : fills G O F (timeB s) = boxB F := by
  simp [fills,timeB]

theorem realized (D : Fin (2*q) → Box k K) :
    (P.capture d C).emit p (physical C D) = (L.plan G O F).result
      (fun s => L.first (D (timeA s)) s)
      (fun s => L.second (D (timeB s)) s) (L.seed (L.start p)) :=
  (L.result G O F D p).symm

theorem ordinary :
    (P.capture d C).emit p (source C G O F) =
      (L.plan G O F).output (L.seed (L.start p)) := by
  rw [source,L.realized G O F p]
  simp only [time_A,time_B]
  exact (L.plan G O F).result_output _

def insertA (s : Fin q) (M : Box k K) :=
  ((L.plan G O F).siteA s).insert (L.first M s)

def insertB (s : Fin q) (M : Box k K) :=
  ((L.plan G O F).siteB s).insert (L.second M s)

theorem at_A (s : Fin q) (M : Box k K) :
    (P.capture d C).emit p (atCall C (fills G O F) (timeA s) M) =
      L.insertA G O F s M *ᵥ (P.capture d C).emit p (source C G O F) := by
  rw [L.ordinary G O F p]
  let D := update (fills G O F) (timeA s) M
  have hb (i : Fin q) : D (timeB i) = boxB F :=
    (update_of_ne (timeA_ne_timeB s i).symm _ _).trans (time_B _ _ _ _)
  have ha (i : Fin q) (h : i ≠ s) : D (timeA i) = boxA G O F :=
    (update_of_ne (timeA_injective.ne h) _ _).trans (time_A _ _ _ _)
  refine (L.realized G O F p D).trans ?_
  have hp := (L.plan G O F).altered_A (fun i => L.first (D (timeA i)) i)
    (fun i => L.second (D (timeB i)) i) (L.seed (L.start p)) s
    (fun i hi => ⟨congrArg (fun Z => L.first Z i) (ha i hi),
      congrArg (fun Z => L.second Z i) (hb i)⟩) (congrArg (fun Z => L.second Z s) (hb s))
  simpa only [show D (timeA s) = M from update_self _ _ _] using! hp

theorem at_B (s : Fin q) (M : Box k K) :
    (P.capture d C).emit p (atCall C (fills G O F) (timeB s) M) =
      L.insertB G O F s M *ᵥ (P.capture d C).emit p (source C G O F) := by
  rw [L.ordinary G O F p]
  let D := update (fills G O F) (timeB s) M
  have ha (i : Fin q) : D (timeA i) = boxA G O F :=
    (update_of_ne (timeA_ne_timeB i s) _ _).trans (time_A _ _ _ _)
  have hb (i : Fin q) (h : i ≠ s) : D (timeB i) = boxB F :=
    (update_of_ne (timeB_injective.ne h) _ _).trans (time_B _ _ _ _)
  refine (L.realized G O F p D).trans ?_
  have hp := (L.plan G O F).altered_B (fun i => L.first (D (timeA i)) i)
    (fun i => L.second (D (timeB i)) i) (L.seed (L.start p)) s
    (fun i hi => ⟨congrArg (fun Z => L.first Z i) (ha i),
      congrArg (fun Z => L.second Z i) (hb i hi)⟩) (congrArg (fun Z => L.first Z s) (ha s))
  simpa only [show D (timeB s) = M from update_self _ _ _] using! hp

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
