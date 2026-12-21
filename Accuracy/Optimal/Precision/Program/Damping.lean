import Accuracy.Optimal.Precision.Program.Step

/-! # An explicit compensating loss on the non-star private sector -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

variable [NeZero k]

theorem raw_task (D : Bank k K) (g : Bit) (hr : k ≤ R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    Setting.helperB D 0 (budget R g w η) ≤
      mass (successB D.By (some 0)) (budget R g w η D) -
        drain g w η ⊗ₖ budget R g w η D := by
  let A := successB D.By (some 0)
  let W := budget (K := K) R g w η
  let M (c : Bit) := ((choosePair c 0 A)ᴴ * choosePair c 0 A) ⊗ₖ W D
  have hg (c : Bit) :
      (∑ o : D.Outcome R (bx K c), Iso.back (D.deliver (bx K c) c 0 A o)
        ((1 : CMatrix (Fin k)) ⊗ₖ W (D.change (bx K c) o))) ≤
      M c - (if c = g then drain g w η ⊗ₖ W D else 0) := by
    by_cases hc : c = g
    · subst c
      have hh := Helper.send_le (L := D.after R (bx K g)) (choosePair g 0 A)
        (D.submit (bx K g)) (fun o => W (D.change (bx K g) o))
          (submit_target D g hr hw ha hb)
      rw [show A = successB D.By (some 0) by rfl,choose_loss,left_sub] at hh
      rw [ite_eq_left rfl]
      exact hh
    · rw [ite_eq_right hc,sub_zero]
      exact (D.deliver_exact (bx K c) c 0 A (D.accept_B c 0) _ _
        (submit_other D ((NeZero.pos k).trans_le hr) (by simp [bx,hc]))).le
  refine (Finset.sum_le_sum (s := Finset.univ) fun c _ => hg c).trans_eq ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,M,← Iso.right_sum,choose_gram]
  rfl

theorem routeB_budget [NeZero K] (S : Setting k K q R) (D : Bank k K)
    (h : D.charge R q q) (g : Bit) (hr : k ≤ R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    (Setting.routeB D R).pull 1 (budget R g w η) ≤
      (1 - drain g w η) ⊗ₖ budget R g w η D := by
  let W := budget (K := K) R g w η
  have hy : Setting.helperB D 1 W = mass (successB D.By (some 1)) (W D) :=
    other_task D S.positive _ _ _ (fun c => D.accept_B c 1) (fun c => by simp [bKey,byKey,bx])
  have he := S.full_B D h (W D)
  rw [show (budget (K:=K) R g w η) = W by rfl,Setting.pull_B,left_sub,← he]
  simp only [Matrix.one_apply_eq,one_smul,testEffect_one,Bit,Fin.sum_univ_two]
  rw [hy]
  have hx := raw_task D g hr hw ha hb
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (add_le_add hx le_rfl))) ?_
  simp only [W,mass]
  exact le_of_eq (by abel)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
