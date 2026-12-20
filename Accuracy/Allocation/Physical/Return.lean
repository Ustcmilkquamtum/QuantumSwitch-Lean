import Accuracy.Allocation.Physical.TraceWords
import Accuracy.Allocation.Physical.Tracks

/-! # Contracting the complete continuation of a stopped history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

theorem move3 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid E] (f : A → B → C → D → E) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem move4 {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [AddCommMonoid F] (f : A → B → C → D → E → F) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => move3 _

variable {I : Type} [Fintype I] [DecidableEq I] {T X Y : Register} {Z : CMatrix (Pair I)}
  {P : Stop I T X Y}

namespace Stop

abbrev forward (P : Stop I T X Y) (Z : CMatrix (Pair I)) (j : P.back.J) :=
  (P.back.get j).amp (L Z) 1 1

theorem contraction (hp : P.back.Sound) (hz : ‖Z‖ ≤ 1/2)
    (U V : Matrix (T × P.R) X ℂ) (x y : X) :
    (∑ j : P.back.J, ∑ v, ∑ i,
      star ((P.forward Z j v * U) i x) * (P.forward Z j v * V) i y) =
        (Uᴴ * V) x y := by
  have he := congrArg (fun G : CMatrix (T × P.R) => (Uᴴ * G * V) x y) (hp.preserved Z hz)
  simp only [Suffix.totalGram,Ensemble.total,Tape.gram,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.sum_apply,Matrix.mul_one] at he
  simp only [dot_suffix]
  exact he

theorem marked_contraction (hp : P.back.Sound) (hz : ‖Z‖ ≤ 1/2) (a b : Pair I)
    (U V : Matrix (T × P.R) X ℂ) (x y : X) :
    (∑ j : P.back.J, ∑ v, ∑ v',
      marks (P.back.get j).m (siteMark Z a b) v v' *
        (∑ i, star ((P.forward Z j v * U) i x) * (P.forward Z j v' * V) i y)) = 0 := by
  have he := congrArg (fun G : CMatrix (T × P.R) => (Uᴴ * G * V) x y) (hp.cancelled Z hz a b)
  simp only [Suffix.marked,Ensemble.total,Tape.loss,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply] at he
  simp only [dot_suffix_pair]
  exact he

def fed (P : Stop I T X Y) (Z : CMatrix (Pair I)) (a b : T)
    (w : P.front.letters) :=
  (Matrix.single a b (1 : ℂ) ⊗ₖ (1 : CMatrix P.R)) * P.front.amp (L Z) 1 1 w

theorem fed_dot (P : Stop I T X Y) (Z : CMatrix (Pair I)) (a d b : T)
    (w v : P.front.letters) :
    (P.fed Z a b w)ᴴ * P.fed Z d b v =
      if a = d then (P.fed Z b b w)ᴴ * P.fed Z b b v else 0 := by
  have hs : (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single d b 1 =
      if a = d then Matrix.single b b 1 else 0 := by
    ext i j
    by_cases h : a = d
    · subst a
      simp
    · simp [h,Matrix.mul_apply,mul_ite,ite_and,Matrix.single_apply]
  simp only [fed,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ _ (P.front.amp _ _ _ v), ← Matrix.mul_kronecker_mul,hs]
  by_cases h : a = d
  · simp [h,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul]
  · simp [h]

end Stop

end QuantumSwitch.Accuracy.Allocation.Physical
