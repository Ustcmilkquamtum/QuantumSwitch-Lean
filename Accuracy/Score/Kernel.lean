import Accuracy.Score.Signs

/-!
# Matrix product rule for the Haar-averaged polynomial kernel

H indexes one coefficient of a homogeneous failure branch. The Haar
Gram factor is already included in its successful word columns. Hence
only the two tensor metrics depend on x, and their derivatives have
opposite signs. Neither square root needs to be differentiated.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

theorem Jet.reduction {x : Raw I} {P : Raw I → CMatrix A} {Q : Raw I → CMatrix B}
    {D : I → I → CMatrix A} {F : I → I → CMatrix B}
    (hp : Jet x P D) (hq : Jet x Q F) (H : Matrix (I × A) B ℂ) :
    Jet x (fun y => reduction H (P y) (Q y))
      (fun i j => reduction H (D i j) (Q x) + reduction (turn H) (F i j) (P x)) := by
  have he := (((hq.transpose.left H).right Hᴴ).mul
    (hp.spectator (1 : CMatrix I))).marginal
  have hh (i j : I) : Score.reduction (turn H) (F i j) (P x) =
      Score.reduction H (P x) (F i j) := (reduction_turn H (P x) _).symm
  simp only [hh]
  simpa only [Score.reduction, partialTraceB_add, add_comm] using he

theorem center_sub (M N : CMatrix I) : center (M-N) = center M - center N := by
  rw [center, center, center, scalar, scalar, scalar, Matrix.trace_sub, sub_div, sub_smul]
  abel

variable {m q : ℕ}
abbrev Coeff (I : Type) (m q : ℕ) := Matrix (I × Words m I) (Words q I) ℂ

def kernel (H : Coeff I m q) (p : ℝ) (x : Raw I) : CMatrix I :=
  reduction H (power m (erasure p x)) (power q (success p x))

def shift (H : Coeff I m q) (p : ℝ) (x : Raw I) (i j : I) : CMatrix I :=
  variation H (erasure p x) (power q (success p x)) i j -
    variation (turn H) (success p x) (power m (erasure p x)) i j

theorem kernel_jet (H : Coeff I m q) (p : ℝ) (x : Raw I) :
    Jet x (kernel H p) (fun i j => ((p : ℂ) / 2) • shift H p x i j) := by
  unfold kernel shift variation unit
  have he := ((erasure_jet p x).power m).reduction ((success_jet p x).power q) H
  simp only [site_smul, ← Finset.smul_sum, reduction_smul] at he
  simpa only [neg_div, neg_smul, smul_add, smul_neg,
    smul_sub, sub_eq_add_neg] using he

theorem kernel_smooth (H : Coeff I m q) (p : ℝ) :
    Smooth (fun x => center (kernel H p x)) := ((kernel_jet H p 0).center).smooth

theorem kernel_score [Nonempty I] (H : Coeff I m q) (p : ℝ) (x : Raw I) :
    score (fun y => center (kernel H p y)) x =
      p / 2 * (signed H (erasure p x) (power q (success p x)) -
        signed (turn H) (success p x) (power m (erasure p x))) / Fintype.card I := by
  rw [((kernel_jet H p x).center).score_eq]
  simp only [center_smul, shift, center_sub, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, signed]
  rw [show (p : ℂ) / 2 = ((p/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem kernel_nonneg (H : Coeff I m q) {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/4)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) : 0 ≤ (kernel H p x).trace.re :=
  reduction_nonneg H (power_nonneg m (erasure_posDef hp hx).posSemidef.nonneg)
    (power_nonneg q (success_posDef hp.le hq hx).posSemidef.nonneg)

theorem kernel_bound [Nonempty I] {H : Coeff I m q} {α p : ℝ}
    (hH : low α (Γ I m) * H = H) (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    score (fun y => center (kernel H p y)) x ≤
      p / 2 * (α / p + 2 * q / (Fintype.card I : ℝ)^2) * (kernel H p x).trace.re := by
  have he := erasure_sign hH ha hp (erasure_bounds hp.le hx).1
    (power_nonneg q (success_posDef hp.le hq hx).posSemidef.nonneg)
  have hs := success_sign (turn H) (success_lower hp.le hq hx)
    (power_nonneg m (erasure_posDef hp hx).posSemidef.nonneg)
  rw [← reduction_turn H] at hs
  rw [kernel_score]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub he hs) (by positivity : 0 ≤ p / 2))
    (Nat.cast_nonneg _)).trans ?_
  unfold kernel
  apply le_of_eq
  field_simp
  ring

end QuantumSwitch.Accuracy.Score
