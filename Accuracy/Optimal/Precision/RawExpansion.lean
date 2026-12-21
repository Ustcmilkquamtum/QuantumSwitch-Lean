import Accuracy.Optimal.Precision.SpoolIso

/-!
# Moving processing on inaccessible registers through a purified circuit

Every coefficient of the completed chain is a sum over ordinary Kraus
histories. The proof separates the two tensor factors before closing the
live register, so the private map is independent of the protocol.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 650000

variable {X Y E : Register} {q : ℕ}

namespace Deck

variable (P : Deck (Device k K) X Y E q)

def physical (A B : Fin q → Box k K) (s : Fin q) (p : PairEnv k K) :
    Matrix (P.live s.succ) (P.live s.castSucc) ℂ :=
  (P.gate s).apply (A s p.1) (B s p.2)

def ray (A B : Fin q → Box k K) (v : P.live 0 → ℂ) :
    (t : Fin (q+1)) → History k K t.val → P.live t → ℂ :=
  Fin.induction (motive := fun t => History k K t.val → P.live t → ℂ)
    (fun _ => v) (fun s f h => P.physical A B s (h (Fin.last s.val)) *ᵥ f (Path.drop h))

theorem ray_succ (A B : Fin q → Box k K) (v : P.live 0 → ℂ)
    (s : Fin q) (h : History k K (s.val+1)) :
    P.ray A B v s.succ h =
      P.physical A B s (h (Fin.last s.val)) *ᵥ P.ray A B v s.castSucc (Path.drop h) := by
  rw [ray,Fin.induction_succ]

end Deck

namespace Recording

variable (R : Recording k K q) (P : Deck (Device k K) X Y E q)

def start (d : R.live 0) (v : P.live 0 → ℂ) : R.initialSpace P → ℂ :=
  fun x => v x.1 * (1 : CMatrix (R.live 0)) x.2 d

theorem raw_expansion (A B : Basis k → Box k K) (d : R.live 0) (v : P.live 0 → ℂ)
    (U : Basis k) (t : Fin (q+1))
    (r : Tape k t.val) (y : P.live t) (l : R.live t) :
    (R.run P A B (R.start P d v)).state U t (r,y,l) =
      ∑ h, P.ray (fun _ => A U) (fun _ => B U) v t h y * R.privateMatrix t d (r,l) h := by
  induction t using Fin.induction with
  | zero =>
    let _ : Unique (History k K (0:Fin (q+1)).val) :=
      ⟨⟨Fin.elim0⟩,fun _ => funext (fun i => Fin.elim0 i)⟩
    rw [Fintype.sum_unique]
    rfl
  | succ s ih =>
    rw [Chain.state_succ]
    let E := PairEnv k K
    let H := History k K s.val
    let a (x : P.live s.castSucc) (h : H) :=
      P.ray (fun _ => A U) (fun _ => B U) v s.castSucc h x
    let b (x : P.live s.castSucc) (p : E) :=
      P.physical (fun _ => A U) (fun _ => B U) s p y x
    let i (m : R.live s.castSucc) (h : H) := R.privateMatrix s.castSucc d (Path.drop r,m) h
    let j (m : R.live s.castSucc) (p : E) :=
      stitch (R.A s) (R.B s) (r (Fin.last s.val),l) (p,m)
    let e : H × E ≃ History k K s.succ.val :=
      (Equiv.prodComm _ _).trans (Path.snoc _ _)
    rw [← e.sum_comp]
    change (∑ z : P.live s.castSucc × R.live s.castSucc,
      (∑ p : E, b z.1 p * j z.2 p) *
      (R.run P A B (R.start P d v)).state U s.castSucc (Path.drop r,z.1,z.2)) = _
    have hw (z : P.live s.castSucc × R.live s.castSucc) :
        (R.run P A B (R.start P d v)).state U s.castSucc (Path.drop r,z.1,z.2) =
          ∑ h : H, a z.1 h * i z.2 h := ih _ _ _
    simp only [hw]
    refine (collect_pair a b i j).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have h₁ : e p (Fin.last s.val) = p.2 := Path.last_snoc _ _
    have h₂ : Path.drop (e p) = p.1 := Path.drop_snoc _ _
    rw [Deck.ray_succ,privateMatrix_succ,h₁,h₂]
    rfl

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
