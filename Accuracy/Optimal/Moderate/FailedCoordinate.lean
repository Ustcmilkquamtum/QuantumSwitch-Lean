import Accuracy.Optimal.Moderate.Holds
import Accuracy.Optimal.Moderate.BankCost

/-!
# The common retired subspace on every failed list

The current failed test is supported on the orthogonal complement of
the current live projector. Later updates only enlarge this complement.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

theorem op_fail (d : Bit) (z : Config k) (j : Job) (r : R.Outcome z j)
    (hf : R.mark .fail d z j r = true) :
    ((1 - (choose d (R.after z j r)).Q) ⊗ₖ
      (1 : CMatrix (Memory (R.after z j r)))) * R.op z j r = R.op z j r := by
  cases j with
  | idle => simp [mark] at hf
  | first =>
    cases r <;> simp [mark,Selection.includes,failed] at hf
    subst d
    change ((1-z.1.Q) ⊗ₖ (1 : CMatrix (z.1.Mem × z.2.Mem))) *
      leftPart (Real.sqrt (1/2) • ((1-z.1.Q) ⊗ₖ z.1.guard R.first)) (z.2.guard R.second) =
      leftPart (Real.sqrt (1/2) • ((1-z.1.Q) ⊗ₖ z.1.guard R.first)) (z.2.guard R.second)
    rw [leftPart_scale,Matrix.mul_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      z.1.proj.one_sub.isIdempotentElem.eq]
  | second =>
    cases r <;> simp [mark,Selection.includes,failed] at hf
    subst d
    change ((1-z.2.Q) ⊗ₖ (1 : CMatrix (z.1.Mem × z.2.Mem))) *
      rightPart (Real.sqrt (1/2) • ((1-z.2.Q) ⊗ₖ z.2.guard R.second)) (z.1.guard R.first) =
      rightPart (Real.sqrt (1/2) • ((1-z.2.Q) ⊗ₖ z.2.guard R.second)) (z.1.guard R.first)
    rw [rightPart_scale,Matrix.mul_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      z.2.proj.one_sub.isIdempotentElem.eq]

theorem failed_holds (C : Protocol k n) (D : Fin n → Geometry k) (d : Bit)
    {m : ℕ} (hm : m ≤ n) (a : (R.scan C D m).Index) (v : State C)
    {i : Fin n} (hi : i ∈ R.sites .fail d a) :
    Holds i (1 - (choose d ((R.scan C D m).state a)).Q) ((R.scan C D m).vector a v) := by
  induction m with
  | zero =>
    have hh := Ensemble.selected_lt (R.instrument n) C D 0 a (R.pick n .fail d) hi
    omega
  | succ m ih =>
    revert a
    unfold sites scan
    rw [Ensemble.run_succ (R.instrument n) C D hm]
    intro a
    dsimp only [Ensemble.advance] at a ⊢
    obtain ⟨l,f,r⟩ := a
    let s : Fin n := ⟨m,hm⟩
    let z : Config k := (R.scan C D m).state l
    let I := R.sites .fail d l
    change i ∈ submit (R.mark .fail d z (taskAt f) r) s I →
      Holds i (1 - (choose d (R.after z (taskAt f) r)).Q)
        (stageX s (R.op z (taskAt f) r)
          (readSlot C s (D s) f ((R.scan C D m).vector l v)))
    intro hs
    by_cases he : i = s
    · subst i
      have hn : s ∉ I := fun h => Nat.lt_irrefl m
        (Ensemble.selected_lt (t := s) (R.instrument n) C D m l (R.pick n .fail d) h)
      have hf : R.mark .fail d z (taskAt f) r = true := by
        by_contra hf
        exact hn (by simpa [submit,hf] using hs)
      exact Holds.local (R.op_fail d z (taskAt f) r hf) _
    · have hu : i ∈ I := by
        unfold submit at hs
        split at hs
        · exact (Finset.mem_insert.mp hs).resolve_left he
        · exact hs
      have hx := ih (Nat.le_of_succ_le hm) l hu
      exact (((hx.read he (D s) f).next he (R.op z (taskAt f) r)).retired
        (R.next_active d z (taskAt f) r))

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
