import Accuracy.TwoSidedCorrection.PortDimension

/-!
# Scalar normalizations for equations (84) and (85)

The amplitudes w and z have the same denominator. In particular no
normalization hypothesis is imposed on the shorter vector z.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Young Finset

noncomputable section

variable {d n : ℕ} {μ ν : YoungDiagram}

def dimension (d : ℕ) (ν : YoungDiagram) : ℝ := (weyl d ν : ℝ) * specht ν

def coeff (d : ℕ) (a : YoungDiagram → ℝ) (ν : YoungDiagram) : ℝ :=
  a ν / Real.sqrt (dimension d ν)

def ratioAt (d : ℕ) (ν : YoungDiagram) (i : ℕ) : ℝ :=
  (weyl d ν : ℝ) / weyl d (shrink ν i)

def singular (d : ℕ) (w z : YoungDiagram → ℝ) (p : YoungDiagram × ℕ) : ℝ :=
  ratioAt d p.1 p.2 * z (shrink p.1 p.2) / w p.1

def probability (d : ℕ) (w : YoungDiagram → ℝ) (p : YoungDiagram × ℕ) : ℝ :=
  w p.1 ^ 2 / (d * ratioAt d p.1 p.2)

theorem dimension_pos (hv : ν.colLen 0 ≤ d) : 0 < dimension d ν :=
  mul_pos (Nat.cast_pos.mpr (weyl_pos hv)) (Nat.cast_pos.mpr (specht_pos ν))

theorem coeff_sq (a : YoungDiagram → ℝ) (hv : ν.colLen 0 ≤ d) :
    coeff d a ν ^ 2 = a ν ^ 2 / dimension d ν := by
  rw [coeff, div_pow, Real.sq_sqrt (dimension_pos hv).le]

theorem coeff_ne {a : YoungDiagram → ℝ} (hv : ν.colLen 0 ≤ d) (ha : a ν ≠ 0) :
    coeff d a ν ≠ 0 :=
  div_ne_zero ha (Real.sqrt_pos.mpr (dimension_pos hv)).ne'

theorem Full.ratio_pos (h : Full d ν) {i : ℕ} (hi : i ∈ range d) :
    0 < ratioAt d ν i :=
  div_pos (Nat.cast_pos.mpr (weyl_pos h.height))
    (Nat.cast_pos.mpr (weyl_pos (h.shrink_height hi)))

theorem Full.weight_formula (h : Full d ν) {i : ℕ} (hi : i ∈ range d)
    (w : YoungDiagram → ℝ) :
    coeff d w ν ^ 2 * ((weyl d (shrink ν i) : ℝ) * specht ν) / d =
      probability d w (ν,i) := by
  have hu := weyl_pos h.height
  have hv := weyl_pos (h.shrink_height hi)
  have hf := specht_pos ν
  rw [coeff_sq w h.height, dimension, probability, ratioAt]
  dsimp only
  field_simp

theorem Full.total_weight (h : Full d ν) (hd : 0 < d) (w : YoungDiagram → ℝ) :
    ∑ i ∈ range d, probability d w (ν,i) = w ν ^ 2 := by
  have hs : ∑ i ∈ range d, (weyl d (shrink ν i) : ℝ) = (d : ℝ) * weyl d ν := by
    exact_mod_cast h.sum_dimensions
  rw [sum_congr rfl (fun i hi => (h.weight_formula hi w).symm), ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_mul, hs, coeff_sq w h.height, dimension]
  have hu := weyl_pos h.height
  have hf := specht_pos ν
  field_simp

theorem weight_times_sq {w z : YoungDiagram → ℝ} (hw : w ν ≠ 0) (h : Full d ν)
    {i : ℕ} (hi : i ∈ range d) :
    probability d w (ν,i) * singular d w z (ν,i) ^ 2 =
      z (shrink ν i) ^ 2 * ratioAt d ν i / d := by
  have hr := h.ratio_pos hi
  simp only [probability, singular]
  field_simp

theorem singular_formula (hd : 0 < d) {w z : YoungDiagram → ℝ} (hw : w ν ≠ 0)
    (h : Full d ν) (hn : ν.card = n+1) {i : ℕ} (hi : i ∈ range d) :
    (d : ℝ) / (n + 1) * ((coeff d w ν)⁻¹ ^ 2 *
      (coeff d z (shrink ν i) ^ 2 *
        (1 + ((total ν - total (shrink ν i) : ℤ) : ℝ) / d))) =
      singular d w z (ν,i) ^ 2 := by
  have hm := h.shrink_height hi
  have hv := h.height
  have hu := weyl_pos hv
  have hf := specht_pos ν
  have hu' := weyl_pos hm
  have hf' := specht_pos (shrink ν i)
  have hh := hook_ratio hd hm (h.branch hi)
  rw [h.shrink_size hn hi] at hh
  rw [inv_pow, coeff_sq w hv, coeff_sq z hm, dimension, dimension, singular, ratioAt]
  dsimp only
  have he : 1 + ((total ν - total (shrink ν i) : ℤ) : ℝ) / d =
      ((weyl d ν : ℝ) / ((d : ℝ) * weyl d (shrink ν i))) *
        (((n : ℝ) + 1) * specht (shrink ν i)) / specht ν := by
    rw [hh]
    field_simp
  rw [he]
  field_simp

end

end QuantumSwitch.Accuracy.TwoSided.Ports
