import Accuracy.Optimal.Directional.Count
import Accuracy.Optimal.Directional.Exponential

/-!
# Exponential moment of the two-coordinate count (DB2)

For one group d, the projector tests the two directions x and y on X
and Y. It is zero on an empty site. The variable N is the cardinality
of the exact passing set, with probability computed on the prefix.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

def pairLetter (d : Bit) (x y : Fin k → ℂ) : Release k → ℂ
  | none => 0
  | some (g,i,j) => if g = d then x i * y j else 0

def jointSite (d : Bit) (x y : Fin k → ℂ) := ray (pairLetter d x y)

theorem joint_place (d : Bit) (u v : Axes k) :
    jointSite d (u.dir d) (v.dir d) = u.place (v.line d d) := by
  ext r s
  rcases r with _|⟨g,x,i⟩
  · simp [jointSite,ray,vecMulVec,pairLetter,Axes.place,Matrix.mul_apply]
  rcases s with _|⟨e,y,j⟩
  · simp [jointSite,ray,vecMulVec,pairLetter,Axes.place,Matrix.mul_apply]
  rw [place_pair,Axes.line_entry]
  by_cases h : g = d <;> by_cases he : e = d <;>
    simp [jointSite,ray,vecMulVec,pairLetter,h,he]
  ring

theorem joint_projection (d : Bit) {x y : Fin k → ℂ} (hx : weight x = 1)
    (hy : weight y = 1) : IsStarProjection (jointSite d x y) := by
  let u := linkAxes d hx hx
  let v := linkAxes d hy hy
  have hs : jointSite d x y = u.place (v.line d d) := by
    rw [← joint_place]
    simp [u,v,linkAxes]
  rw [hs]
  constructor
  · exact (u.place_mul _ _).trans (by rw [v.line_mul,ite_eq_left rfl])
  · exact (u.place_adjoint _).trans (by rw [v.line_adj])

theorem joint_le (d : Bit) (u v : Axes k) {γ : ℝ} (hg : 0 ≤ γ) :
    1 + γ • jointSite d (u.dir d) (v.dir d) ≤ Double.test u v γ := by
  obtain ⟨g,hg'⟩ : ∃ g : Bit, g ≠ d := exists_ne d
  rw [test_pair u v hg',joint_place]
  exact add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (line_positive u v g)) hg)

def theta (H : ℝ) := Real.log (1 + gain (slope H))

theorem gain_positive {H : ℝ} (h : 1 ≤ H) : 0 < gain (slope H) :=
  div_pos (sq_pos_of_pos (slope_positive h)) (by
    nlinarith [slope_positive h,slope_le h])

theorem theta_positive {H : ℝ} (h : 1 ≤ H) : 0 < theta H :=
  Real.log_pos (lt_add_of_pos_right _ (gain_positive h))

theorem exp_theta {H : ℝ} (h : 1 ≤ H) : Real.exp (theta H) - 1 = gain (slope H) := by
  rw [theta,Real.exp_log (by linarith [gain_positive h])]
  ring

variable [NeZero k] [NeZero K] {R : ℕ} {X Y E : Register}

/-- The same fixed positive exponent works at all cuts. -/
theorem db2 (S : Setting k K q R) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ) (hr : weight r = 1)
    (U : Basis k) (i : Fin (q+1)) {L : ℝ} (hL : 1 ≤ L) (hq : load q k ≤ L)
    (hcap : Capacity K k R S.c L) (d : Bit) (x y : Fin k → ℂ)
    (hx : weight x = 1) (hy : weight y = 1) :
    let f := prefixVector S a P F r U i
    (∑ s : Finset (Fin i.val), Real.exp (theta S.B * s.card) * Count.probability (jointSite d x y) f s) ≤
      Real.exp (Double.rate K S.c S.B * L) := by
  intro f
  simp_rw [mul_comm (theta S.B),Real.exp_nat_mul]
  rw [Count.generating (joint_projection d hx hy),exp_theta S.large]
  let u := linkAxes d hx hx
  let v := linkAxes d hy hy
  have hl : jointSite d x y = jointSite d (u.dir d) (v.dir d) := by simp [u,v,linkAxes]
  have hg := (gain_positive S.large).le
  have hp := (add_nonneg zero_le_one
    (smul_nonneg hg (joint_projection d hx hy).nonneg)).posSemidef
  have ht := slope_positive S.large
  refine (exponential S a P F r hr U i hL hq hcap u v
    (t := slope S.B) (abs_of_pos ht).le _ hp
    (Or.inl (by rw [hl]; exact joint_le _ _ _ hg))).trans (Real.exp_le_exp.mpr ?_)
  have ha := Double.large_rate K S.c S.B
  exact mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hL))
    (by nlinarith [slope_le S.large])

end QuantumSwitch.Accuracy.Optimal.Directional
