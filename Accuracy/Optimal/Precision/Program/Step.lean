import Accuracy.Optimal.Precision.Program.Submit

/-! # Untouched banks and the single affected B-X direction -/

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

theorem right_sub {X Y : Type} (A : CMatrix X) (B D : CMatrix Y) :
    A ⊗ₖ (B-D) = A ⊗ₖ B - A ⊗ₖ D := by
  ext
  simp [mul_sub]

theorem left_sub {X Y : Type} (A B : CMatrix X) (D : CMatrix Y) :
    (A-B) ⊗ₖ D = A ⊗ₖ D - B ⊗ₖ D := by
  ext
  simp [sub_mul]

def drain (g : Bit) (w : Fin k → ℂ) (η : ℝ) : CMatrix (Raw k) :=
  η • Iso.back (keepRaw (bell 3 • (1 : CMatrix (Record k))))
    (move g g (factorOn 0 (ray w)))

theorem choose_loss (D : Bank k K) :
    Iso.back (choosePair g 0 (successB D.By (some 0)))
      ((1 : CMatrix (Fin k)) ⊗ₖ damp w η) =
      (choosePair g 0 (successB D.By (some 0)))ᴴ * choosePair g 0 (successB D.By (some 0)) -
        drain g w η := by
  rw [damp,right_sub,Matrix.one_kronecker_one,Matrix.kronecker_smul,
    show ∀ A : Matrix (Pair k) (Raw k) ℂ, ∀ M : CMatrix (Pair k),
      Iso.back A (1-M) = Aᴴ*A - Iso.back A M by
        intro A M; rw [Iso.back,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Iso.back],
    Iso.back_scale,choose_back]
  rfl

variable [NeZero k]

theorem other_task (D : Bank k K) (hr : 0 < R) (i : Bit → Key K) (b : Bit)
    (A : CMatrix (Record k)) (h : ∀ c, Accepted ((D (i c)).active (shrinks (i c))) c b A)
    (hi : ∀ c, i c ≠ bx K g) :
    D.task i b A (budget R g w η) = mass A (budget R g w η D) := by
  rw [mass,← choose_gram b,Iso.right_sum]
  exact Finset.sum_congr rfl fun c _ =>
    D.deliver_exact _ _ _ _ (h c) _ _ (submit_other D hr (hi c))

theorem routeA_budget [NeZero K] (S : Setting k K q R) (D : Bank k K)
    (h : D.charge R q q) (pick : Tag K → Bool) :
    (S.routeA D h pick).pull 1 (budget R g w η) =
      (1 : CMatrix (Raw k)) ⊗ₖ budget R g w η D := by
  have hh (a : Tag K) (r : Bit × Bit) :
      S.helperA D h a r (budget R g w η) =
        mass (S.matrix D h (helper a r.1 r.2)) (budget R g w η D) :=
    other_task D S.positive _ _ _ (fun c => S.accept_A D h a r.1 r.2 c)
      (fun c => by simp [aKey,bx])
  rw [Setting.pull_A]
  simp only [Matrix.one_apply_eq,one_smul,hh,testEffect_one]
  exact S.full_A D h _


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
