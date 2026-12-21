import Accuracy.Optimal.Moments.Settings
import Accuracy.Optimal.Moments.Gain

/-! # Control under every positive inverse test on the derivative side -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem input_test (i : Fin q) (V : Basis k) {g : CMatrix (Data k)}
    (hg : Tested (width A (load q k)) g) :
    Bound (1 + (11/load q k)*(A/k)) ((D.slot i).plug (V.val*g⁻¹)) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hw := zero_lt_one.trans_le h.width_bound
  have hx : 1 / width A (load q k) ≤ 1 / Real.sqrt (load q k) :=
    one_div_le_one_div_of_le (by positivity) (width_wide h.large h.full)
  have hr := h.parameter
  have hs : (1 / width A (load q k))^2 ≤ 1 / load q k := by
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans_eq ?_
    rw [div_pow,Real.sq_sqrt hl.le,one_pow]
  have ht : 1 / width A (load q k) ≤ 1 := (div_le_one hw).mpr h.width_bound
  rcases hg.inverse h.width_bound with ⟨u,c,d,hd,hb,he⟩|⟨u,c,e,hne,he⟩
  · rw [he]
    rw [div_pow,one_pow] at hs
    have hu : 1 / load q k ≤ 1 := (div_le_one hl).mpr h.full
    apply ((h.localGood i).radial ha.le (D.iso i) V u c hd (hb.trans (hs.trans hu))).mono
    rw [show 11/load q k = 11*(1/load q k) by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
  rw [he]
  have h₁ := mul_le_mul hx hr h.nn (by positivity)
  rw [← sq,div_pow,Real.sq_sqrt hl.le,one_pow] at h₁
  apply ((h.localGood i).tilt ha.le h.nn (D.iso i) V u hne (by positivity) ht).mono
  rw [show 11/load q k = 11*(1/load q k) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

theorem tilt_frame (V : Basis k) (t : Fin (q+1)) {g : CMatrix (Data k)}
    (hg : Tested (width A (load q k)) g) :
    weight (D.value (V.val*g⁻¹) t) ≤ Real.exp (exponent A*k) := by
  have ha := zero_lt_one.trans_le h.large
  have hl := zero_lt_one.trans_le h.full
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine (D.value_exp h.normalized (by positivity : 0 ≤ (11/load q k)*(A/k))
    (fun i => h.input_test i V hg) t).trans_eq ?_
  congr 1
  calc
    _ = (11/load q k)*(A/k)*((k:ℝ)^2*load q k) := by rw [load_id]
    _ = _ := by unfold exponent; field_simp

omit [NeZero k] in
theorem scale (hm : 64*constantRate A*m ≤ k) {z : ℂ}
    (hz : ‖z‖ ≤ strength k (width A (load q k)) A (constantRate A)) :
    Scale k m (load q k) (width A (load q k)) A (constantRate A) r z := by
  have hd := constantRate_ge h.large
  refine ⟨h.full,width_wide h.large h.full,h.large,hd,?_,h.nn,h.small,hz⟩
  have he : (m:ℝ) ≤ k := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m),
      (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  exact_mod_cast he

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
