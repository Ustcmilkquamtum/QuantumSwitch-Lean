import Accuracy.Optimal.Shared.Calibration.Code

/-!
# Uniform calibration after adaptive projections

The same eight rotations serve every admissible tuple, including tuples
selected after measurements. The reconstruction is an exact identity
and the product bound holds in all pairs of input and output orientations.
-/

open Matrix QIT MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower.Frame

namespace Calibration

variable {k n : ℕ} {c α δ : ℝ} {p : Orient (Pair k) n}

theorem SpreadOut.mono (hp : SpreadOut ⌊α*k⌋₊ δ p) (hc : c ≤ α) :
    SpreadOut ⌊c*k⌋₊ δ p := by
  have hm : ⌊c*k⌋₊ ≤ ⌊α*k⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right hc (by positivity))
  exact fun a d h b e P Q hP hQ hi hj => hp a d h b e P Q hP hQ (hi.trans hm) (hj.trans hm)

theorem exists_code [NeZero k] [NeZero n] (hn : 8 ≤ n) (hc : 0 < c)
    (ha : 2*c ≤ α) (hd : 0 ≤ δ) (hs : n^2*(4*δ) ≤ 2) (ht : n*δ ≤ 1/2)
    (hw : (draws (Pair k) n).real {p | SpreadOut ⌊α*k⌋₊ δ p}ᶜ ≤ Real.exp (-1024*k)) :
    ∃ O : Orient (Pair k) n, CalibrationCode O c (codeBound c n) := by
  have hca : c ≤ α := by linarith
  obtain ⟨p,hp,h⟩ := base_choice (spreadOut_closed _ _).measurableSet hw
    (c:=c) (fun _ hx => (robust hn hd hs hx).mono hca)
  refine ⟨align p,align_zero _,?_⟩
  intro X Y hX hY
  have hP : Admissible c (X,Y) := ⟨hX,hY⟩
  obtain ⟨t,ht'⟩ := h (X,Y) hP
  obtain ⟨C,hC⟩ := corrected hc ((robust hn hd hs hp).mono ha)
    (SpreadOut.mono hp hca) hd ht hP ht'
  exact ⟨_,t,align_corrected hC⟩

theorem eight :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ O : Orient (Pair k) 8, CalibrationCode O c B := by
  obtain ⟨α,ha,h⟩ := spreadOut_likely 8 (δ:=1/6400) (M:=1024) (by norm_num) (by norm_num)
  let c := min (α/2) (1/2)
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hca : 2*c ≤ α := by linarith [show c ≤ α/2 from min_le_left _ _]
  refine ⟨c,codeBound c 8,hc,min_le_right _ _,le_trans (by norm_num) codeBound_ge,?_⟩
  apply eventually_atTop.mp
  filter_upwards [h,eventually_ge_atTop 1] with k hk hk'
  let _ : NeZero k := ⟨by omega⟩
  exact exists_code (n:=8) (by decide) hc hca (δ:=1/6400) (by norm_num)
    (by norm_num) (by norm_num) hk

end Calibration

theorem calibration :
    ∃ K : ℕ, ∃ _ : NeZero K, ∃ c B : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ B ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ O : Fin K → Haar.Frame (Pair k), CalibrationCode O c B :=
  ⟨8,inferInstance,Calibration.eight⟩

end QuantumSwitch.Accuracy.Optimal.Shared
