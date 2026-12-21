import Accuracy.Optimal.Precision.RouteArms

/-!
# Completeness on the entire private input
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 32768

variable {q R : ℕ} [NeZero k] [NeZero K]

def mass (A : CMatrix (Record k)) {M : Type} (V : CMatrix M) :=
  ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ V

namespace Setting

variable (S : Setting k K q R) (D : Bank k K) (h : D.charge R q q)

theorem full_A (V : CMatrix (D.bundle R)) :
    failEffect ((S.plan D h).successA S.G S.B) V +
      (∑ a : Tag K, (mass (S.matrix D h (primary a)) V +
        ∑ r : Bit × Bit, mass (S.matrix D h (helper a r.1 r.2)) V)) =
      (1 : CMatrix (Raw k)) ⊗ₖ V := by
  let A := (S.plan D h).successA S.G S.B
  have ht := congrArg (fun H => H ⊗ₖ V) (keepRaw_complete A (S.complete_A D h))
  rw [Matrix.add_kronecker, Iso.right_sum, Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_option] at ht
  exact ht

include S h in
theorem full_B (V : CMatrix (D.bundle R)) :
    failEffect (successB D.By) V +
      (mass (successB D.By none) V + ∑ b : Bit, mass (successB D.By (some b)) V) =
      (1 : CMatrix (Raw k)) ⊗ₖ V := by
  have ht := congrArg (fun H => H ⊗ₖ V)
    (keepRaw_complete (successB D.By) (S.complete_B D h))
  rw [Matrix.add_kronecker, Iso.right_sum,Fintype.sum_option] at ht
  exact ht

theorem valid_A (pick : Tag K → Bool) : (S.routeA D h pick).Valid := by
  rw [Routing.valid_iff,pull_A]
  have hh (a : Tag K) (r : Bit × Bit) :
      S.helperA D h a r (fun _ => 1) =
        mass (S.matrix D h (helper a r.1 r.2)) (1 : CMatrix (D.bundle R)) :=
    D.task_one S.positive _ _ _ (S.accept_A D h a r.1 r.2)
  simp only [Matrix.one_apply_eq,one_smul,hh,testEffect_one]
  exact (S.full_A D h 1).trans Matrix.one_kronecker_one

include S h in
theorem valid_B : (routeB D R).Valid := by
  rw [Routing.valid_iff,pull_B]
  have hh (b : Bit) :
      helperB (R := R) D b (fun _ => 1) =
        mass (successB D.By (some b)) (1 : CMatrix (D.bundle R)) :=
    D.task_one S.positive _ _ _ (fun c => D.accept_B c b)
  simp only [Matrix.one_apply_eq,one_smul,hh,testEffect_one]
  exact (S.full_B D h 1).trans Matrix.one_kronecker_one

include S h in
theorem unaffected_B (u : Axes k) (η : ℝ) :
    (routeB D R).pull 1 (fun D => (watch K u).value D R η) =
      (1 : CMatrix (Raw k)) ⊗ₖ (watch K u).value D R η := by
  rw [pull_B]
  have hh (b : Bit) :
      helperB D b (fun D => (watch K u).value D R η) =
        mass (successB D.By (some b)) ((watch K u).value D R η) := by
    refine D.task_pass S.positive _ _ _ (fun c => D.accept_B c b) _ ?_ η
    intro c
    fin_cases b <;> rfl
  simp only [Matrix.one_apply_eq,one_smul,hh,testEffect_one]
  exact S.full_B D h _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
