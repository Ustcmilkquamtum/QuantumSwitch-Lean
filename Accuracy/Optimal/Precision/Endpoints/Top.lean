import Accuracy.Optimal.Precision.Endpoints.Front

/-! # Contractions from the full physical state to the two readouts -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

open Capture PhysicalPlan World

variable {D : Type} [DecidableEq D] [Fintype D]

def plane (D : Type) [DecidableEq D] (P : CMatrix (Tape k q)) :=
  adjoin (regroup k q D) (window P)

omit [Fintype D] in
theorem plane_eq (P : CMatrix (Tape k q)) :
    plane D P = (1 : CMatrix (Fin k)) ⊗ₖ
      ((P ⊗ₖ (1 : CMatrix D)) ⊗ₖ (1 : CMatrix (Fin k))) :=
  (split_entry _ _ _).symm

def inside (X : Type) (k : ℕ) : Fin k × Hidden k X ≃ Pair k × X where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reverse_legs (X : Type) [DecidableEq X] (M : CMatrix (Pair k)) :
    ends X M = adjoin (inside X k) M := by
  ext p r
  simp only [ends,Matrix.of_apply,adjoin.entry,inside,Equiv.coe_fn_mk,Matrix.one_apply,
    mul_ite,mul_one,mul_zero]

theorem legs_bound (X : Type) [DecidableEq X] [Fintype X]
    (O : Angles k K) (a : Tag K) (c : Bit) :
    Bound 1 (ends X (orient O a c)) := by
  rw [reverse_legs]
  exact adjoin.bound _ (orient_bound O a c)

theorem legs_comm (P : CMatrix (Tape k q)) (M : CMatrix (Pair k)) :
    plane D P * ends (Tape k q × D) M = ends (Tape k q × D) M * plane D P := by
  let X := Tape k q × D
  let A := P ⊗ₖ (1 : CMatrix D)
  let E := inside X k
  have hp : plane D P = Iso.perm ((1 : CMatrix (Pair k)) ⊗ₖ A) E E := by
    rw [plane_eq]
    ext ⟨p,s,i⟩ ⟨r,t,j⟩
    simp only [E,inside,A,Iso.perm,Matrix.of_apply,Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hp,reverse_legs]
  change _ * Iso.perm (M ⊗ₖ (1 : CMatrix X)) E E =
      Iso.perm (M ⊗ₖ (1 : CMatrix X)) E E * _
  rw [Iso.perm_mul,Iso.perm_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

structure Fits {X : Type} [Fintype X] [DecidableEq X]
    (M : CMatrix X) (x : X → ℂ) (b : ℝ) : Prop where
  all : weight x ≤ 1
  excess : weight ((1-M) *ᵥ x) ≤ b

theorem Fits.move {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : CMatrix X} {N : CMatrix Y} {x : X → ℂ} {b : ℝ}
    (h : Fits M x b) {T : Matrix Y X ℂ} (ht : Bound 1 T) (hm : N*T = T*M) :
    Fits N (T *ᵥ x) b := by
  refine ⟨(ht _).trans (by rw [one_mul]; exact h.all),?_⟩
  have he : (1-N)*T = T*(1-M) := by
    rw [Matrix.sub_mul,Matrix.one_mul,hm,Matrix.mul_sub,Matrix.mul_one]
  rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec]
  exact (ht _).trans (by rw [one_mul]; exact h.excess)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
