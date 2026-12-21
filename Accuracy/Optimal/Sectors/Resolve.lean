import Accuracy.Optimal.Sectors.Source

/-! # Simultaneous estimates from a single polynomial continuation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable [NeZero k] {F : Field k n X} {a : L.Rows (Data k)}
  {M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ}

namespace Calibrated

variable (h : Calibrated F A T)
include h

theorem ready (hM : ∀ g, F g = Layers.sample a M g) (u : Axes k) :
    Ready (mix u L n) (width A T) (exponent A) (coeff a M) := by
  have hv : Tracks a (actual F) (coeff a M) := ⟨M,funext fun V => hM V.val,rfl⟩
  have ha : 1 ≤ A := (show (1:ℝ) ≤ 4 by norm_num).trans h.large
  have hp := exponent_nn ha
  have hb : 0 ≤ exponent A*k := by positivity
  constructor
  · apply mag_le _ zero_le_one
    rw [← hv.size,one_pow]
    exact mean_weight_le _ h.weight
  intro G hG
  apply small_mag hb
  rw [lift_adj]
  rcases hG with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
  · rw [WordAct.adj]
    have hs := hv.records ((u.rep n).act gᴴ)
    change Lower.weight (liftOp X ((1 : CMatrix (L.Space (Data k))) ⊗ₖ
      (u.rep n).act gᴴ) *ᵥ coeff a M) ≤ _
    rw [← hs.size]
    exact mean_weight_le _ (fun V => h.record u V hg.1.dagger)
  rw [WordAct.adj,Matrix.conjTranspose_nonsing_inv,(hg.pd (width_ge ha h.full)).isHermitian.eq]
  change Lower.weight (liftOp X (L.action g⁻¹ ⊗ₖ (1 : CMatrix (Tape k n))) *ᵥ coeff a M) ≤ _
  rw [coeff_change]
  exact mean_weight_le _ fun V => by rw [← hM]; exact h.tests V hg

theorem integrated (hM : ∀ g, F g = Layers.sample a M g) (u : Axes k)
    (ht : 0 < t) (hb : Real.exp t-1 ≤ 1/A) :
    energy (cfc (fun x : ℝ => Real.exp (t*x)) (number u L n X)) (coeff a M) ≤
      Real.exp (A*k*T*(Real.exp t-1)) := by
  have hv : Tracks a (actual F) (coeff a M) := ⟨M,funext fun V => hM V.val,rfl⟩
  rw [number_mean u hv]
  let B := u.shade n (t/2) ⊗ₖ (1 : CMatrix X)
  have he : Bᴴ * B = u.shade n t ⊗ₖ (1 : CMatrix X) := by
    simp only [B,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      u.shade_adj,u.shade_add,add_halves,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← he]
  simp only [energy_gram]
  exact mean_weight_le _ fun V => by rw [← energy_gram,he]; exact h.count u V ht hb

theorem height (hM : ∀ g, F g = Layers.sample a M g)
    (ht : 64 ≤ t) (hA : 48*A ≤ t) :
    Lower.weight (rowAbove L k n ⌊t*k*T⌋₊ X *ᵥ coeff a M) ≤ Real.exp (-(1/4)*t*k*T) := by
  apply row_estimate _ h.full ht hA
  intro w hw
  rw [onFrame,coeff_change]
  exact mean_weight_le _ fun V => by rw [← hM]; exact h.line V hw

theorem sectors : SectorBound (small A) (Sectors.large A) (threshold A) T (actual F) := by
  obtain ⟨L,a,M,hM⟩ := realize F h.polynomial
  obtain ⟨hc,hc',he,hB,hB',ht₀,ht₁⟩ := constants h.large
  have ha : 1 ≤ A := (show (1:ℝ) ≤ 4 by norm_num).trans h.large
  have ha' := zero_lt_one.trans_le ha
  have hT := zero_lt_one.trans_le h.full
  refine ⟨L,a,coeff a M,⟨M,funext fun V => hM V.val,rfl⟩,fun u =>
    ⟨commute u L n X,?_,?_,?_⟩⟩
  · refine (h.integrated hM u hc he).trans (Real.exp_le_exp.mpr ?_)
    have hh := ((le_div_iff₀' ha').mp he).trans hB
    rw [show A*k*T*(Real.exp (small A)-1) = A*(Real.exp (small A)-1)*(k*T) by ring]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · intro t ht
    have ht' := ht₀.trans ht
    have hp : 0 < t := by linarith only [ht']
    refine (h.height hM ht' (ht₁.trans ht)).trans
      (le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le hB))
    gcongr
  intro t ht b i j hij
  have hp : 0 < t := by linarith only [ht₀,ht]
  have hn : 0 ≤ constant A := by unfold constant; positivity
  refine (quadratic_both ha h.full hp (h.ready hM u) b hij).trans ?_
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB' hp.le) _

end Calibrated

end QuantumSwitch.Accuracy.Optimal.Sectors
