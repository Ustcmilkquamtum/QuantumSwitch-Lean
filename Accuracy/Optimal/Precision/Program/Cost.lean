import Accuracy.Optimal.Precision.Program.Prefix

/-! # The budget holds at every partial run of the original comb -/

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

theorem lift_mono (S : Type) [Fintype S] [DecidableEq S] (X : Register) {M : Register}
    {V W : CMatrix M} (h : V ≤ W) : lift S X V ≤ lift S X W :=
  Iso.left_mono zero_le_one (Iso.left_mono zero_le_one h)

theorem lift_scale (S : Type) [Fintype S] [DecidableEq S] (X M : Register)
    (v : ℝ) : lift S X (M := M) (v • 1) = v • 1 := by
  rw [lift,Matrix.kronecker_smul,Matrix.kronecker_smul,
    Matrix.one_kronecker_one,Matrix.one_kronecker_one]

theorem initial_upper (E : Epoch k K) (he : ∀ i, E.bank i = Bank.origin k K)
    (g : Bit) (hr : 0 < R) (hw : lengthSq w = 1) :
    E.value (budget R g w (1/4)) ≤ Real.exp (2*(1/4)*R) • 1 := by
  let b : ℝ := Real.exp (2*(1/4)*R)
  have h : E.value (R := R) (fun _ => b • 1) = b • 1 := by
    rw [scalar_diag E (fun _ => b)]
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [show Real.exp (2*(1/4)*R) = b by rfl,← h]
  refine Sector.mono ?_
  intro i
  change budget R g w (1/4) (E.bank i) ≤ b • 1
  rw [he]
  exact origin hr hw.le (by norm_num) le_rfl _

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

theorem cost_zero (g : Bit) (hw : lengthSq w = 1) :
    stock S C a g w 0 ≤ Real.exp (2*(1/4)*R) • 1 := by
  let L := S.staged C a
  let W := S.opened (Setting.select q a) 0
  refine le_trans (lift_mono (Transcript k 0 0) (L.deck.live 0)
    (M := W.space) (initial_upper W.epoch (fun _ => rfl) g S.positive hw)) ?_
  exact (lift_scale _ _ _ _).le

theorem cost_prefix (g : Bit) (hr : k ≤ R) (hw : lengthSq w = 1) (t : Fin (q+1)) :
    testReal (stock S C a g w t)
      (priorRun S C a F p (F.U.val * groupShift g w (1/13)) t) ≤ Real.exp (2*(1/4)*R) := by
  induction t using Fin.induction with
  | zero =>
    let L := S.staged C a
    refine (testReal_mono (cost_zero S C a g hw) (L.seed (L.start p))).trans ?_
    rw [testReal_scale,testReal_id,L.start_weight,mul_one]
  | succ i ih =>
    unfold priorRun
    erw [TwoStage.run_step]
    exact (test_back (roll_B S C a F i g hr hw) _).trans
      ((test_back (roll_A S C a F i g w) _).trans ih)

theorem cost_through (g : Bit) (hr : k ≤ R) (hw : lengthSq w = 1) :
    testReal (afterA S C a s g w)
      (through S C a F p s (F.U.val * groupShift g w (1/13))) ≤ Real.exp (2*(1/4)*R) :=
  (test_back (roll_A S C a F s g w) _).trans (cost_prefix S C a F p g hr hw s.castSucc)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
