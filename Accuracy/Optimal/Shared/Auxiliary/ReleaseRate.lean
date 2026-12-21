import Accuracy.Optimal.Shared.Auxiliary.Release

/-!
# Uniform tails for arbitrary fixed probabilities

The threshold multiplier depends only on the two probabilities. The
exceptional weight decays in the retirement size even for very large
lists relative to the ambient dimension.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

def angle (ph pa : ℝ) := min (1/2) (ph / (8*pa))

theorem angle_valid {ph pa : ℝ} (hh : 0 < ph) (ha : 0 < pa) :
    0 < angle ph pa ∧ angle ph pa ≤ 1 ∧
    pa * (Real.exp (angle ph pa) - 1) ≤ ph * (1/4) := by
  let θ := angle ph pa
  have hp : 0 < θ := lt_min (by norm_num) (by positivity)
  have hb : θ ≤ 1/2 := min_le_left _ _
  have hc : θ ≤ ph / (8*pa) := min_le_right _ _
  refine ⟨hp,le_trans hb (by norm_num),?_⟩
  have he := Real.add_one_le_exp (-θ)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  have ht : Real.exp θ ≤ 2 := by nlinarith [Real.exp_pos θ]
  have ht' : Real.exp θ - 1 ≤ 2 * θ := by nlinarith
  refine (mul_le_mul_of_nonneg_left ht' ha.le).trans ?_
  rw [le_div_iff₀ (by positivity)] at hc
  linarith

def multiplier (ph pa : ℝ) := ⌈32 / angle ph pa ^ 2⌉₊

theorem multiplier_pos {ph pa : ℝ} (hh : 0 < ph) (ha : 0 < pa) :
    0 < multiplier ph pa := by
  have ht := (angle_valid hh ha).1
  exact Nat.ceil_pos.mpr (by positivity)

theorem release_rate {ph pa : ℝ} (hh : 0 < ph) (ha : 0 < pa)
    {k R h : ℕ} (hk : k ≤ R) (hle : multiplier ph pa * R ≤ h) :
    symDimension k h * Real.exp (-angle ph pa*h) * Real.exp (6 * (1/4) * R) ≤
      Real.exp (-(R : ℝ)) := by
  obtain ⟨ht,ht',_⟩ := angle_valid hh ha
  let θ := angle ph pa
  change 0 < θ at ht
  change θ ≤ 1 at ht'
  change symDimension k h * Real.exp (-θ*h) * Real.exp (6 * (1/4) * R) ≤ _
  have hm : 32 / θ^2 ≤ (multiplier ph pa : ℝ) := Nat.le_ceil _
  have hl : 32 * (R:ℝ) ≤ θ^2*h := by
    rw [div_le_iff₀ (pow_pos ht _)] at hm
    have hu : (multiplier ph pa:ℝ)*R ≤ h := by exact_mod_cast hle
    refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg R)).trans ?_
    rw [mul_comm (multiplier ph pa:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg θ)
  have hf : k ≤ h := hk.trans ((Nat.le_mul_of_pos_left R (multiplier_pos hh ha)).trans hle)
  have hk' : (k : ℝ) ≤ R := by exact_mod_cast hk
  have hθ : θ^2 ≤ θ := by nlinarith [show 0 < θ from ht,show θ ≤ 1 from ht']
  have hs : θ^2 * (h : ℝ) ≤ θ*h := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg h)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (symDimension_decay hf ht (by linarith)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem Program.tail {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {R q h : ℕ} {P : Retirer T R} {X : Register}
    (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) {ph pa : ℝ} (hh : 0 < ph) (ha : 0 < pa) (ht : ph+pa ≤ 1)
    (hle : multiplier ph pa * R ≤ h) :
    p.pull ph pa (Program.bad T h) ≤ Real.exp (-(R : ℝ)) • (1 : CMatrix (Wires T X 0 0)) := by
  have hp := (Nat.mul_pos (multiplier_pos hh ha) (Fintype.card_pos.trans_le hr)).trans_le hle
  obtain ⟨hθ,_,hc⟩ := angle_valid hh ha
  refine (p.row hr hh.le ha.le ht (by norm_num) le_rfl hθ.le hc hp).trans ?_
  exact smul_le_smul_of_nonneg_right (release_rate hh ha hr hle) zero_le_one

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
