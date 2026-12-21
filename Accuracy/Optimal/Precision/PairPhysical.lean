import Accuracy.Optimal.Precision.PairSetup

/-!
# Exact physical realization of the local slot

The A label is split into reset and raw components. Recombining them
in the apparatus recovers a sum over the original physical Kraus
operators. The B operation and the remaining work are then applied
to the live registers alone.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 2048

variable {X Y M N L : Register}

def Compatible (A : ADevice k K M N) (G : Geometry k) : Prop :=
  ∀ (m : M) (n : N) (f : Reset k K),
    ∃ (C : Fin K → CMatrix (Pair k)) (a : Tag K) (δ : ℂ),
      ∀ (u v : Record k), A (some u,n) ((f,.inl v),m) = testA G C a δ u v

namespace Round

variable (P : Round (Device k K) X Y)

theorem privateA_entry (A : ADevice k K M N) (m : M) (n : N)
    (u v : P.R) (r : Release k) (e : Raw k) (f : Reset k K) :
    P.privateA A (r,u,n) (e,f,v,m) = if u = v then A (r,n) ((f,e),m) else 0 := by
  simp [privateA, Iso.perm, enterPerm,leavePerm,Matrix.one_apply,mul_ite]

theorem afterB_entry (B : Box k K) (J : BDevice k K N L)
    (a : Tag K) (s : Fin 4) (u : P.R) (n : N) (i : Data k) (y : Y) (l : L) :
    P.afterB B J (y,l) ((a,s,u,n),i) =
      ∑ f, P.secondCall B f y ((a,s,i),u) * J l (f,n) := rfl

variable [NeZero k] [NeZero K]

theorem route_branch (T : Links k K) (B : Box k K) {A : ADevice k K M N}
    (J : BDevice k K N L) {G : Geometry k} (hc : Compatible A G) :
    (P.route T B A J).TestBranch G := by
  rintro ⟨f,v,m⟩ ⟨u,n⟩
  obtain ⟨C,a,δ,ha⟩ := hc m n f
  refine ⟨C,a,if u = v then δ else 0,fun p q => ?_⟩
  change P.privateA A _ _ = _
  rw [privateA_entry,ha]
  by_cases huv : u = v <;> simp [huv,testA]

theorem beforeA_entry (T : Links k K) (x : X) (m v : M) (u : Code k K)
    (f : Reset k K) (j : P.R) :
    P.beforeA T M (u,f,j,v) (x,m) = if v = m then P.prepare T f (u,j) x else 0 := by
  simp [beforeA, Iso.perm, Iso.expose, prePerm,Matrix.one_apply,mul_ite]

theorem firstCall_A (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (f : Reset k K) (e : Raw k) (y : Port k K) (j : P.R) (x : X) :
    P.firstCall (boxA G O F) (f,e) (y,j) x =
      ∑ u : Code k K, coreA G O F.VA e y u * P.prepare F.T f (u,j) x := by
  have hm :
      P.firstCall (boxA G O F) (f,e) =
        (coreA G O F.VA e ⊗ₖ (1 : CMatrix P.R)) * P.prepare F.T f := by
    rw [firstCall, boxA, install, prepare, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_assoc (coreA G O F.VA e)]
  rw [hm,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply, mul_ite,ite_mul]

theorem open_physical (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (B : Box k K) (A : ADevice k K M N) (J : BDevice k K N L)
    (r : Release k) (a : Tag K) (s : Fin 4) (u : P.R) (n : N) (i : Data k)
    (x : X) (m : M) :
    (P.route F.T B A J).openA G O F.VA (r,(a,s,u,n),i) (x,m) =
      ∑ e, P.firstCall (boxA G O F) e ((a,s,i),u) x * A (r,n) (e,m) := by
  rw [Route.openA_entry]
  have he (v : Code k K) :
      (∑ t : P.inMem M,
        (∑ e, P.privateA A (r,u,n) (e,t) * coreA G O F.VA e (a,s,i) v) *
          P.beforeA F.T M (v,t) (x,m)) =
      ∑ f, ∑ e,
        (A (r,n) ((f,e),m) * coreA G O F.VA e (a,s,i) v) * P.prepare F.T f (v,u) x := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fintype.sum_prod_type]
    simp only [privateA,beforeA,Iso.perm, Iso.expose, enterPerm,leavePerm,prePerm,
      Equiv.coe_fn_mk,Equiv.refl_apply,Matrix.of_apply,Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp [ite_mul,mul_ite,add_mul,Finset.sum_mul,Finset.sum_ite_irrel]
  simp only [he]
  conv => rhs; rw [Fintype.sum_prod_type]
  simp only [firstCall_A, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
