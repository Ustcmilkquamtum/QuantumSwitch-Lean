import Accuracy.Optimal.Moderate.Components

/-!
# One retiring private memory

The configuration keeps the live projector and the number of coordinates
still stored. The finite quadrature is chosen independently of the test
direction and of the physical input.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

variable {A B : Type} [Fintype A] [Fintype B]

theorem projection_bound {P : CMatrix A} (hp : IsStarProjection P) : Bound 1 P := by
  intro v
  have hs : Pᴴ = P := hp.isSelfAdjoint
  have hh := adjoint_pair P (P *ᵥ v) v
  rw [hs,mulVec_mulVec,hp.isIdempotentElem.eq,overlap_self] at hh
  have hh' := congrArg Complex.re hh
  rw [Complex.ofReal_re] at hh'
  linarith only [hh',overlap_re_le (P *ᵥ v) v]

theorem kron_proj {P : CMatrix A} {Q : CMatrix B}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    IsStarProjection (P ⊗ₖ Q) := by
  refine ⟨?_,?_⟩
  · change (P ⊗ₖ Q) * (P ⊗ₖ Q) = _
    rw [← Matrix.mul_kronecker_mul,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
  · change (P ⊗ₖ Q)ᴴ = _
    rw [Matrix.conjTranspose_kronecker,show Pᴴ = P from hp.isSelfAdjoint,
      show Qᴴ = Q from hq.isSelfAdjoint]

structure Bank (k : ℕ) where
  len : ℕ
  Q : CMatrix (Fin k)
  proj : IsStarProjection Q

namespace Bank

variable {k R : ℕ} (z : Bank k)

def initial (k : ℕ) : Bank k := ⟨0,1,IsStarProjection.one _⟩

abbrev Mem := Words z.len (Fin k)
abbrev guard (R : ℕ) : CMatrix z.Mem := Shared.retained z.len R z.Q

theorem guard_proj (R : ℕ) : IsStarProjection (z.guard R) :=
  retained_proj _ _ z.proj

theorem guard_initial (k R : ℕ) : (initial k).guard R = 1 :=
  retained_empty R 1

variable [NeZero k]

def rule (R : ℕ) : SphereRule (Fin k) (z.len+1) (3*R) :=
  Classical.choice (sphereRule_exists _ _ _)

abbrev Event (R : ℕ) := (z.rule R).Route

abbrev after (e : z.Event R) : Bank k :=
  ⟨(z.rule R).routeLen e,(z.rule R).routeQ z.Q e,(z.rule R).routeQ_proj z.proj e⟩

def op (e : z.Event R) : Matrix (Fin k × (z.after e).Mem) (Fin k × z.Mem) ℂ :=
  (z.rule R).route z.Q 0 (1/2) (1/2) e

theorem complete (hR : k ≤ R) :
    ∑ e : z.Event R, (z.op e)ᴴ * z.op e = (1 : CMatrix (Fin k)) ⊗ₖ z.guard R :=
  (z.rule R).route_complete (ph := 1/2) (pa := 1/2) z.proj ((NeZero.pos _).trans_le hR)
    (by norm_num) (by norm_num) (by norm_num) 0

theorem compatible (hR : k ≤ R) (e : z.Event R) :
    ((1 : CMatrix (Fin k)) ⊗ₖ (z.after e).guard R) * z.op e = z.op e :=
  (z.rule R).route_support z.proj ((NeZero.pos _).trans_le hR) 0 (1/2) (1/2) e

theorem active (e : z.Event R) : (z.after e).Q * z.Q = (z.after e).Q := by
  cases e with
  | helper o => exact (z.rule R).nextQ_mul true z.proj o
  | _ => exact z.proj.isIdempotentElem.eq

theorem test_add (R : ℕ) :
    z.op (R := R) .test + z.op (R := R) .testFail =
      Real.sqrt (1/2) • ((1 : CMatrix (Fin k)) ⊗ₖ z.guard R) := by
  change Real.sqrt (1/2) • (z.Q ⊗ₖ z.guard R) +
    Real.sqrt (1/2) • ((1 - z.Q) ⊗ₖ z.guard R) = _
  rw [← smul_add,← Matrix.add_kronecker,add_sub_cancel]

end Bank


end QuantumSwitch.Accuracy.Optimal.Moderate
