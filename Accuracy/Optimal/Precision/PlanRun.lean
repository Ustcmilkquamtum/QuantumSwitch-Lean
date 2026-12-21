import Accuracy.Optimal.Precision.PlanProduct

/-!
# Expansion through any partial adaptive circuit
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

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)

def seed (v : Fin k → L.deck.live 0 → ℂ) : L.live 0 → ℂ :=
  fun u => v u.1.2.2 u.2.1 * (if u.2.2 = L.tapes.start then 1 else 0)

def start (p : Trial K) (r : Fin k) :=
  L.deck.first *ᵥ fun i => input k p (i,r)

variable [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (D : Fin (2*q) → Box k K) (v : Fin k → L.deck.live 0 → ℂ)

def run := (L.plan G O F).run (fun s => L.first (D (timeA s)) s)
  (fun s => L.second (D (timeB s)) s) (L.seed v)

def vectors (r : Fin k) := L.deck.ray (fun s => D (timeA s)) (fun s => D (timeB s)) (v r)

theorem run_value (t : Fin (q+1)) (x y : Tape k t.val) (r : Fin k)
    (i : L.deck.live t) (m : L.tapes.live t) :
    L.run G O F D v t ((x,y,r),i,m) =
      ∑ h, L.vectors D v r t h i * L.display.archive t h x y m := by
  induction t using Fin.induction with
  | zero =>
    let _ : Unique (History k K (0:Fin (q+1)).val) :=
      ⟨⟨Fin.elim0⟩,fun _ => funext (fun i => Fin.elim0 i)⟩
    rw [Fintype.sum_unique]
    change v r i * _ = v r i * _
    exact congrArg (v r i * ·) (L.display.initial _ _ _ _).symm
  | succ s ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (Path.snoc _ s.val).surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := (Path.snoc _ s.val).surjective y
    have hs := L.round_product s x y a b r (D (timeA s)) (D (timeB s))
      (L.run G O F D v s.castSucc) (L.vectors D v r s.castSucc)
      (fun h => L.display.archive s.castSucc h x y)
      (fun j l => ih x y j l) i m
    erw [run,TwoStage.run_step]
    refine hs.trans ?_
    erw [← Equiv.sum_comp (Path.snoc (PairEnv k K) s.val),
      Fintype.sum_prod_type (α₁ := PairEnv k K) (α₂ := History k K s.val),
      Fintype.sum_prod_type (α₁ := Env k K) (α₂ := Env k K)]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun h _ => ?_
    erw [L.display.successor]
    unfold vectors
    erw [Deck.ray_succ,Path.last_snoc,Path.drop_snoc]
    rfl

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
