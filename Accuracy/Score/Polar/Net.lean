import Accuracy.Score.Polar.QuadraticTest

/-! # The one-net Hermitian Gaussian tail estimate of A.S2.1 -/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem extremal (Y : Herm I) : ∃ v : Vec I, ‖v‖ = 1 ∧ |test v Y| = ‖Y‖ := by
  let _ : CStarAlgebra (CMatrix I) := {}
  have hh : Y.val.IsHermitian := Y.property
  have hs := CStarAlgebra.norm_or_neg_norm_mem_spectrum Y.val Y.property
  rw [hh.spectrum_real_eq_range_eigenvalues] at hs
  have he (i : I) : test (hh.eigenvectorBasis i) Y = hh.eigenvalues i := by
    rw [test_eval]
    exact (hh.eigenvalues_eq i).symm
  rcases hs with ⟨i,hi⟩ | ⟨i,hi⟩
  · refine ⟨_, hh.eigenvectorBasis.orthonormal.1 i, ?_⟩
    rw [he,hi,abs_of_nonneg (norm_nonneg _)]
    rfl
  · refine ⟨_, hh.eigenvectorBasis.orthonormal.1 i, ?_⟩
    rw [he,hi,abs_neg,abs_of_nonneg (norm_nonneg _)]
    rfl

omit [Nonempty I] in
theorem test_approx (Y : Herm I) {v u : Vec I} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hd : ‖v - u‖ ≤ 1/4) : |test v Y - test u Y| ≤ ‖Y‖ / 2 := by
  let L := action Y.val
  have hr : test v Y - test u Y = (⟪v-u,L v⟫_ℂ + ⟪u,L (v-u)⟫_ℂ).re := by
    rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    rfl
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (v-u) (L v)).trans
    (mul_le_mul hd (L.le_opNorm v) (norm_nonneg _) (by norm_num))
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) u (L (v-u))).trans
    (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _))) (norm_nonneg _))
  rw [hv] at h₁
  rw [hu] at h₂
  rw [hr]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  change _ ≤ ‖L‖ / 2
  linarith

theorem test_net (Y : Herm I) {s : Finset (Vec I)} (hs : SphereNet 4 s)
    (hv : ∀ v ∈ s, |test v Y| ≤ 1/8) : ‖Y‖ ≤ 1/4 := by
  obtain ⟨v,hv',he⟩ := extremal Y
  obtain ⟨u,hu,hd⟩ := hs.cover v hv'
  have hx := test_approx Y hv' (hs.unit u hu) (by norm_num at hd; linarith)
  have hb := abs_add_le (test v Y - test u Y) (test u Y)
  rw [sub_add_cancel] at hb
  linarith [hv u hu]

theorem one_tail {v : Vec I} (hv : ‖v‖ = 1) :
    (normal I).real {Y | 1/8 < |test v Y|} ≤ Real.exp (-(rate I / 64)) := by
  have hm : MeasurableSet {Y | 1/8 < |test v Y|} :=
    measurableSet_lt measurable_const (test_continuous v).abs.measurable
  rw [normal,Measure.real,Measure.map_apply (sample_continuous I).measurable hm]
  have hp := root_pos I
  have hh := test_tail hv hv (show 0 ≤ 4 * root I by positivity)
  rw [mul_pow, show (root I)^2 = (Fintype.card I:ℝ) from Real.sq_sqrt (by positivity)] at hh
  rw [show rate I / 64 = 4^2 * (Fintype.card I:ℝ) by unfold rate;ring]
  refine (measureReal_mono ?_).trans hh.le
  intro x hx
  change 1/8 < |test v (sample x)| at hx
  rw [sample_test, abs_mul, abs_of_pos (σ_pos I),σ,lt_inv_mul_iff₀ (by positivity)] at hx
  change 4 * root I < ‖⟪v,action (array x) v⟫_ℂ‖
  exact lt_of_lt_of_le (by linarith only [hx]) (Complex.abs_re_le_norm _)

theorem sharp_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (normal I).real {Y | 1/4 < ‖Y‖} ≤
      (9:ℝ) ^ (2*Fintype.card I) * Real.exp (-(rate I / 64)) := by
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 4)
  let bad (v : Vec I) := {Y | 1/8 < |test v Y|}
  refine (union_bound (μ := normal I) (s := s) bad ?_
    (fun u hu => one_tail (hs.unit u hu))).trans ?_
  · intro Y h
    exact not_lt.mpr (test_net Y hs fun v hv => not_lt.mp (h v hv))
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast hs.size

theorem note_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (normal I).real {Y | 1/4 < ‖Y‖} ≤
        2 * (9:ℝ) ^ (2*Fintype.card I) * Real.exp (-(rate I / 64)) ∧
      2 * (9:ℝ) ^ (2*Fintype.card I) * Real.exp (-(rate I / 64)) ≤ 1/2 := by
  constructor
  · refine (sharp_tail I).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₁ : (9:ℝ)^2 ≤ (1/4) * (Real.exp 1)^16 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 16]
  have h₂ : (1/4:ℝ) ^ Fintype.card I ≤ 1/4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num) (Fintype.card_pos (α := I))
  have h₃ := pow_le_pow_left₀ (by norm_num) h₁ (Fintype.card I)
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul] at h₃
  rw [pow_mul,show rate I / 64 = (Fintype.card I : ℝ) * ((16:ℕ) * (1:ℝ)) by
    unfold rate;push_cast;ring]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂
    (Real.exp_pos ((Fintype.card I:ℝ) * ((16:ℕ) * (1:ℝ)))).le]

end QuantumSwitch.Accuracy.Score.Polar
