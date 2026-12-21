import Accuracy.Optimal.Shared.Auxiliary.Wires

/-! # Complete and tilted effects at one arbitrary submission -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] {m n R : ℕ}
  {Q : CMatrix T}

theorem inserted_one (X : Register) (m : ℕ) (A : CMatrix T) (B : CMatrix (Words n T)) :
    inserted X (wordPower m A) ((1 : CMatrix T) ⊗ₖ B) =
      factor (Register.of (X × T)) (wordPower m A) B := by
  have h := arrange_factor (m:=m) X false A B
  simp only [Bool.false_eq_true,ite_false] at h
  rw [inserted,← h]
  ext i j
  simp

theorem inserted_sum {J : Type} [Fintype J] (X : Register) (A : CMatrix (Words m T))
    (B : J → CMatrix (T × Words n T)) :
    ∑ j, inserted X A (B j) = inserted X A (∑ j, B j) := by
  ext i j
  simp only [inserted,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.mul_sum]

theorem inserted_mono (X : Register) {A : CMatrix (Words m T)} (ha : 0 ≤ A)
    {B C : CMatrix (T × Words n T)} (h : B ≤ C) :
    inserted X A B ≤ inserted X A C := by
  rw [Matrix.le_iff]
  exact (Matrix.le_iff.mp (Moments.kron_mono
    ((Matrix.PosSemidef.one (n := X.basis)).kronecker ha.posSemidef) h)).submatrix
      (arrange T X m n false).symm

variable [Nonempty T] (P : Retirer T R) {ph pa : ℝ} (X : Register) (m : ℕ)

abbrev submit (ph pa : ℝ) (Q : CMatrix T) (r : P.Label n) :=
  wireMap X m r.isTest (P.move ph pa Q r)

theorem submit_total (d : Bool) (hq : IsStarProjection Q) (hr : 0 < R)
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) :
    ∑ r : P.Label n, (P.submit X m ph pa Q r)ᴴ *
      factor (remains T X r.isTest) (1 : CMatrix (Words (m+r.isTest.toNat) T))
        (retained ((P.rule n).routeLen r) R (post (P.rule n) d Q r)) *
      P.submit X m ph pa Q r =
        factor (Register.of (X × T)) (1 : CMatrix (Words m T)) (retained n R Q) := by
  have he (r : P.Label n) := wire_pull X m r.isTest (P.move ph pa Q r) 1
    (retained ((P.rule n).routeLen r) R (post (P.rule n) d Q r))
  simp only [wordPower_one,ite_self,move,Matrix.mul_assoc,
    post_support _ d hq hr] at he
  simp only [submit,move,Matrix.mul_assoc,he]
  rw [inserted_sum,(P.rule n).route_complete hq hr hh ha ht]
  simpa only [wordPower_one] using inserted_one X m (1 : CMatrix T) (retained n R Q)

theorem submit_bound (hq : IsStarProjection Q) (hr : Fintype.card T ≤ R)
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1) {w : T → ℂ} (hw : lengthSq w ≤ 1)
    {η θ : ℝ} (hη : 0 ≤ η) (hb : η ≤ 1/4) (hθ : 0 ≤ θ)
    (hc : pa * (Real.exp θ - 1) ≤ ph * η) :
    ∑ r : P.Label n, (P.submit X m ph pa Q r)ᴴ *
      factor (remains T X r.isTest) (wordPower (m+r.isTest.toNat) (boost w θ))
        (liveValue ((P.rule n).routeLen r) R (post (P.rule n) true Q r) w η) *
      P.submit X m ph pa Q r ≤
        factor (Register.of (X × T)) (wordPower m (boost w θ)) (liveValue n R Q w η) := by
  simp only [submit,wire_pull]
  rw [inserted_sum,← inserted_one]
  exact inserted_mono X (wordPower_nonneg _ (boost_pos w hθ))
    ((P.rule n).route_bound hq hr hh ha ht P.resetTo hw hη hb hc)

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
