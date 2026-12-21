import Accuracy.Optimal.Shared.Process

/-!
# Routing an incoming tensor factor

The test operation keeps the factor in place. A successful helper
transfer resets its former position to a fixed pure state. Failure
records for the test and helper branches stay separate.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

inductive Routing (O : Type) where
  | test
  | testFail
  | helper (o : O)
  | helperFail
  | ignore
  deriving DecidableEq

namespace Routing

variable {O : Type}

def equiv (O : Type) : Bool ⊕ Bool ⊕ O ≃ Routing O where
  toFun
    | .inl false => .test
    | .inl true => .testFail
    | .inr (.inl false) => .helperFail
    | .inr (.inl true) => .ignore
    | .inr (.inr o) => .helper o
  invFun
    | .test => .inl false
    | .testFail => .inl true
    | .helper o => .inr (.inr o)
    | .helperFail => .inr (.inl false)
    | .ignore => .inr (.inl true)
  left_inv x := by rcases x with (_|_)|((_ | _)|o) <;> rfl
  right_inv x := by cases x <;> rfl

instance [Fintype O] : Fintype (Routing O) := Fintype.ofEquiv _ (equiv O)

theorem sum [Fintype O] {M : Type} [AddCommMonoid M] (g : Routing O → M) :
    ∑ r, g r = (g .test + g .testFail) +
      ((g .helperFail + g .ignore) + ∑ o, g (.helper o)) := by
  rw [← (equiv O).sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_bool,Fintype.sum_bool,add_comm (g ((equiv O) (.inl true))),
    add_comm (g ((equiv O) (.inr (.inl true))))]
  rfl

def isTest : Routing O → Bool
  | .test => true
  | _ => false

end Routing

variable {T : Type} [Fintype T] [DecidableEq T]

def reset (x : T) (U : Type) [DecidableEq U] : Matrix (T × U) U ℂ :=
  Matrix.of fun i j => if i.1 = x ∧ i.2 = j then 1 else 0

theorem reset_pull (x : T) {U : Type} [Fintype U] [DecidableEq U] (M : CMatrix U) :
    (reset x U)ᴴ * ((1 : CMatrix T) ⊗ₖ M) * reset x U = M := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,reset,Matrix.one_apply,ite_and,
    ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem reset_isometry (x : T) (U : Type) [Fintype U] [DecidableEq U] :
    (reset x U)ᴴ * reset x U = 1 := by
  simpa only [one_kronecker_one,Matrix.mul_one] using reset_pull x (1 : CMatrix U)

theorem reset_mul (x : T) {U : Type} [Fintype U] [DecidableEq U] (M : CMatrix U) :
    ((1 : CMatrix T) ⊗ₖ M) * reset x U = reset x U * M := by
  ext ⟨i,j⟩ t
  simp [Matrix.mul_apply,Fintype.sum_prod_type,reset,Matrix.one_apply,ite_and,
    ite_mul,mul_ite,Finset.sum_ite_irrel]

def boost (w : T → ℂ) (θ : ℝ) : CMatrix T := 1 + (Real.exp θ - 1) • ray w

def releaseFactor {O : Type} (w : T → ℂ) (θ : ℝ) (r : Routing O) : CMatrix T :=
  if r.isTest then boost w θ else 1

namespace SphereRule

variable [Nonempty T] {n R : ℕ} (F : SphereRule T (n+1) (3*R)) {Q : CMatrix T}

abbrev Route := Routing F.Outcome

abbrev routeLen : F.Route → ℕ
  | .test => n
  | .testFail => n
  | .helper o => F.nextLen o
  | .helperFail => n
  | .ignore => n

abbrev routeQ (Q : CMatrix T) : F.Route → CMatrix T
  | .helper o => F.nextQ true Q o
  | _ => Q

def route (Q : CMatrix T) (x0 : T) (ph pa : ℝ) :
    (r : F.Route) → Matrix (T × Words (F.routeLen r) T) (T × Words n T) ℂ
  | .test => Real.sqrt pa • (Q ⊗ₖ retained n R Q)
  | .testFail => Real.sqrt pa • ((1 - Q) ⊗ₖ retained n R Q)
  | .helper o => Real.sqrt ph • (reset x0 _ * F.process Q o)
  | .helperFail => Real.sqrt ph • ((1 - Q) ⊗ₖ retained n R Q)
  | .ignore => Real.sqrt (1-ph-pa) • ((1 : CMatrix T) ⊗ₖ retained n R Q)

theorem routeQ_proj (hq : IsStarProjection Q) (r : F.Route) :
    IsStarProjection (F.routeQ Q r) := by
  cases r with
  | helper o => exact F.nextQ_proj true hq o
  | _ => exact hq

theorem route_support (hq : IsStarProjection Q) (hr : 0 < R)
    (x0 : T) (ph pa : ℝ) (r : F.Route) :
    ((1 : CMatrix T) ⊗ₖ retained (F.routeLen r) R (F.routeQ Q r)) * F.route Q x0 ph pa r =
      F.route Q x0 ph pa r := by
  cases r <;> simp only [route,routeQ,routeLen,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,(retained_proj n R hq).isIdempotentElem.eq]
  rw [← Matrix.mul_assoc,reset_mul,Matrix.mul_assoc,F.process_support true hq hr]

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
