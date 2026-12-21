import Accuracy.Optimal.Shared.Auxiliary.Probability
import Mathlib.Data.Multiset.Bind

/-!
# Actual terminal vectors of a finite adaptive program

Histories are counted with multiplicity even when the terminal vectors
coincide. A route whose Kraus matrix is identically zero may be omitted.
Every other outcome, including a failure, stays in the sum.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

structure Leaf (T : Type) where
  external : Register
  released : ℕ
  helpers : ℕ
  live : CMatrix T
  directions : List (T → ℂ)
  vec : Wires T external released helpers → ℂ

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} {P : Retirer T R}
  {ph pa : ℝ}

def Leaf.cost (f : Test T) (z : Leaf T) : ℝ :=
  realForm (factor z.external (f z.released) (1 : CMatrix (Words z.helpers T))) z.vec

def Leaf.kept (R : ℕ) (z : Leaf T) : Prop :=
  factor z.external (1 : CMatrix (Words z.released T)) (retained z.helpers R z.live) *ᵥ
    z.vec = z.vec

def keep (X : Register) (m n R : ℕ) (Q : CMatrix T) : CMatrix (Wires T X m n) :=
  factor X (1 : CMatrix (Words m T)) (retained n R Q)

omit [Nonempty T] in
theorem keep_square (X : Register) (m n R : ℕ) (hq : IsStarProjection Q) :
    keep X m n R Q * keep X m n R Q = keep X m n R Q := by
  rw [keep,factor,← Matrix.mul_kronecker_mul,Matrix.one_kronecker_one,Matrix.one_mul,
    (retained_proj _ _ hq).isIdempotentElem.eq]

omit [Nonempty T] in
theorem keep_effect (X : Register) (m n R : ℕ) (hq : IsStarProjection Q)
    (A : CMatrix (Words m T)) :
    (keep X m n R Q)ᴴ * factor X A (1 : CMatrix (Words n T)) * keep X m n R Q =
      factor X A (retained n R Q) := by
  simp only [keep,factor,Matrix.one_kronecker_one,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,show (retained n R Q)ᴴ = retained n R Q
      from (retained_proj n R hq).isSelfAdjoint,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,(retained_proj _ _ hq).isIdempotentElem.eq]

namespace Program

def outcomes (ph pa : ℝ) : {q m n : ℕ} → {Q : CMatrix T} → {X : Register} →
    P.Program d q m n Q X → List (T → ℂ) → (Wires T X m n → ℂ) → Multiset (Leaf T)
  | _,m,n,Q,X,.stop,D,ξ => {⟨X,m,n,Q,D,keep X m n R Q *ᵥ ξ⟩}
  | _,_,_,_,_,.skip p,D,ξ => p.outcomes ph pa D ξ
  | _,m,n,_,_,.branch _ A _ p,D,ξ =>
      Finset.univ.val.bind fun i => (p i).outcomes ph pa D (localOp T m n (A i) *ᵥ ξ)
  | _,m,_,Q,_,.send (X:=X) p,D,ξ =>
      Finset.univ.val.bind fun r => if P.move ph pa Q r = 0 then 0 else
        (p r).outcomes ph pa (P.record Q D r) (P.submit X m ph pa Q r *ᵥ ξ)

omit [Nonempty T] in
theorem leaf_total (z : Leaf T) : z.cost (fun _ => 1) = lengthSq z.vec := by
  rw [Leaf.cost,factor,Matrix.one_kronecker_one,Matrix.one_kronecker_one,realForm_one]

theorem valid_outcome (p : P.Program d q m n Q X)
    (hr : 0 < R) {D : List (T → ℂ)} {t : ℕ} (h : P.History ph pa d t n m Q D)
    (ξ : Wires T X m n → ℂ) {z : Leaf T} (hz : z ∈ p.outcomes ph pa D ξ) :
    z.kept R ∧ ∃ s ≤ t+q, P.History ph pa d s z.helpers z.released z.live z.directions := by
  induction p generalizing D t with
  | @stop q m n Q X =>
    rw [outcomes,Multiset.mem_singleton] at hz
    subst z
    refine ⟨?_,t,Nat.le_add_right _ _,h⟩
    change keep X m n R Q *ᵥ (keep X m n R Q *ᵥ ξ) = _
    rw [Matrix.mulVec_mulVec,keep_square _ _ _ _ (P.valid ph pa hr h).proj]
  | skip p ih =>
    rw [outcomes] at hz
    obtain ⟨hk,s,hs,he⟩ := ih h.skip ξ hz
    exact ⟨hk,s,by omega,he⟩
  | branch Y A hA p ih =>
    rw [outcomes] at hz
    obtain ⟨i,_,hi⟩ := Multiset.mem_bind.mp hz
    exact ih i h _ hi
  | @send q m n Q X p ih =>
    rw [outcomes] at hz
    obtain ⟨r,_,hr'⟩ := Multiset.mem_bind.mp hz
    split at hr'
    · simp at hr'
    rename_i he
    obtain ⟨hk,s,hs,he⟩ := ih r (h.step r he) _ hr'
    exact ⟨hk,s,by omega,he⟩

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
