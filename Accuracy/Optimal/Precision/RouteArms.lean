import Accuracy.Optimal.Precision.Routing

/-!
# Summing the branches at one history
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 32768

variable {q R : ℕ} [NeZero k]

namespace Bank
variable (D : Bank k K)

def task (i : Bit → Key K) (b : Bit) (A : CMatrix (Record k)) (V : BankValue k K R) :=
  ∑ c : Bit, ∑ o : D.Outcome R (i c), Iso.back (D.deliver (i c) c b A o)
    ((1 : CMatrix (Fin k)) ⊗ₖ V (D.change (i c) o))

theorem task_one (hr : 0 < R) (i : Bit → Key K) (b : Bit) (A : CMatrix (Record k))
    (h : ∀ c, Accepted ((D (i c)).active (shrinks (i c))) c b A) :
    D.task (R := R) i b A (fun _ => 1) =
      ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ (1 : CMatrix (D.bundle R)) := by
  simp only [task,Matrix.one_kronecker_one,Iso.back_identity]
  rw [← choose_gram b, Iso.right_sum]
  exact Finset.sum_congr rfl fun c _ => D.deliver_complete _ _ _ _ hr (h c)

theorem task_pass (hr : 0 < R) (i : Bit → Key K) (b : Bit) (A : CMatrix (Record k))
    (h : ∀ c, Accepted ((D (i c)).active (shrinks (i c))) c b A)
    (T : Tilt k K) (hu : ∀ c, T.use (i c) = false) (η : ℝ) :
    D.task (R := R) i b A (fun D => T.value D R η) =
      ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ T.value D R η := by
  rw [← choose_gram b, Iso.right_sum]
  exact Finset.sum_congr rfl fun c _ => D.deliver_pass _ _ _ _ _ hr (h c) (hu c) η

theorem task_le (hr : k ≤ R) (i : Bit → Key K) (b : Bit) (A : CMatrix (Record k))
    (h : ∀ c, Accepted ((D (i c)).active (shrinks (i c))) c b A)
    (T : Tilt k K) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    D.task (R := R) i b A (fun D => T.value D R η) ≤
      ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ T.value D R η := by
  rw [← choose_gram b, Iso.right_sum]
  exact Finset.sum_le_sum fun c _ => D.deliver_le _ _ _ _ _ hr ha hb (h c)

end Bank

def failEffect {I : Type} [Fintype I] (A : I → CMatrix (Record k))
    {M : Type} (V : CMatrix M) := ((branch A none)ᴴ * branch A none) ⊗ₖ V

def testEffect (A : CMatrix (Record k)) (chosen : Bool) (U : CMatrix (Release k))
    {M : Type} (V : CMatrix M) :=
  Iso.back (keepRaw A) (Iso.back (shutter k chosen) (U ⊗ₖ (1 : CMatrix (Raw k)))) ⊗ₖ V

omit [NeZero k] in
theorem testEffect_one (A : CMatrix (Record k)) (chosen : Bool)
    {M : Type} (V : CMatrix M) :
    testEffect A chosen 1 V = ((keepRaw A)ᴴ * keepRaw A) ⊗ₖ V := by
  rw [testEffect,Matrix.one_kronecker_one,Iso.back_one (shutter_iso _ _),Iso.back_identity]

omit [NeZero k] in
theorem fail_back {I : Type} [Fintype I] (A : I → CMatrix (Record k)) (M : Register)
    (U : CMatrix (Release k)) (V : CMatrix M) :
    Iso.back (silentOutput k (branch A none ⊗ₖ (1 : CMatrix M)))
      (U ⊗ₖ ((1 : CMatrix (Raw k)) ⊗ₖ V)) = U none none • failEffect A V := by
  rw [silent_back,Iso.back_kronecker,Iso.back_identity,
    show Iso.back (1 : CMatrix M) V = V by simp [Iso.back]]
  rfl

namespace Setting

variable [NeZero K] (S : Setting k K q R) (D : Bank k K) (h : D.charge R q q)

abbrev helperA (a : Tag K) (r : Bit × Bit) (V : BankValue k K R) :=
  D.task (fun j => aKey a j r.2) r.2 (S.matrix D h (helper a r.1 r.2)) V

abbrev helperB (b : Bit) (V : BankValue k K R) :=
  D.task (fun j => bKey K j b) b (successB D.By (some b)) V

theorem pull_A (pick : Tag K → Bool) (U : CMatrix (Release k)) (V : BankValue k K R) :
    (S.routeA D h pick).pull U V =
      U none none • failEffect ((S.plan D h).successA S.G S.B) (V D) +
      ∑ a, (testEffect (S.matrix D h (primary a)) (pick a) U (V D) +
        ∑ r, U none none • S.helperA D h a r V) := by
  change (∑ x : TicketA D R, Iso.back (S.actionA D h pick x)
    (U ⊗ₖ ((1 : CMatrix (junkA D x)) ⊗ₖ V (nextA D x)))) = _
  rw [Fintype.sum_option]
  refine congrArg₂ (· + ·) (fail_back _ _ _ _) ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_option]
  refine congrArg₂ (· + ·) (primaryTest_back _ _ _ _ _) ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma,helperA,Bank.task,Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun o _ => silent_back _ _ _

omit [NeZero K] in
theorem pull_B (U : CMatrix (Release k)) (V : BankValue k K R) :
    (routeB D R).pull U V =
      U none none • failEffect (successB D.By) (V D) +
      (testEffect (successB D.By none) true U (V D) +
        ∑ b, U none none • helperB D b V) := by
  change (∑ x : TicketB D R, Iso.back (actionB D x)
    (U ⊗ₖ ((1 : CMatrix (junkB D x)) ⊗ₖ V (nextB D x)))) = _
  rw [Fintype.sum_option]
  refine congrArg₂ (· + ·) (fail_back _ _ _ _) ?_
  rw [Fintype.sum_option]
  refine congrArg₂ (· + ·) (primaryTest_back _ _ _ _ _) ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sigma,helperB,Bank.task,Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun o _ => silent_back _ _ _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
