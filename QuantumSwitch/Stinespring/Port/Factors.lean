import QuantumSwitch.Stinespring.Port.Last

/-!
# Coefficients of the central resource and its compression

The normalized Bell vector contributes the reciprocal square root of
the dimension of the receiver bank. We absorb it into the entries of the
central filter. The hook ratio then cancels the two factors indexed by the
larger diagram in each compressed coefficient.
-/

namespace QuantumSwitch.Port

open Real

noncomputable section

theorem bell_factor {D : ℝ} (hD : 0 < D) (w z : ℝ) :
    (w * √(D / z)) / √D = w / √z := by
  rw [Real.sqrt_div hD.le]
  have hp : √D ≠ 0 := by positivity
  rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hp]

theorem trace_factor {u f k : ℝ} (hu : 0 < u) (hf : 0 < f) (hk : 0 < k) (w : ℝ) :
    ((w / √(k * u * f) : ℝ) : ℂ) ^ 2 * ((u : ℂ) * (f : ℂ)) = ((w ^ 2 / k : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem compress_factor {u v f g d m h : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hf : 0 < f) (hg : 0 < g) (hd : 0 < d) (hm : 0 < m)
    (hr : v / (d * u) = h * g / (m * f)) (w : ℝ) :
    ((w / √(v * g) : ℝ) : ℂ) * (√h : ℂ)⁻¹ *
      ((v : ℂ) / ((d : ℂ) * (u : ℂ))) =
        ((w / √(d * m * u * f) : ℝ) : ℂ) := by
  have hh : 0 < h := by
    have he : 0 < h * g / (m * f) := hr ▸ (show 0 < v / (d * u) by positivity)
    have he' := (div_pos_iff_of_pos_right (show 0 < m * f by positivity)).mp he
    exact (mul_pos_iff_of_pos_right hg).mp he'
  have hs : v / (d * u) * √(d * m * u * f) = √(v * g) * √h := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt hh.le]
    calc
      _ = v / (d * u) * (h * g / (m * f)) * (d * m * u * f) := by rw [← hr, sq]
      _ = _ := by field_simp
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [(eq_div_iff (show √(d * m * u * f) ≠ 0 by positivity)).mpr hs]
  field_simp

end

end QuantumSwitch.Port
