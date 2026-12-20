import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-tensor permutation Gram calculation

Accuracy note, Draft 2, §S4.B, equations (91)–(92). In the even half the
order is ace, cea, eac (identity, forward, reverse). The odd half consists
of the three transpositions. Distances between different permutations of the
same parity are two and distances between opposite parities are one.

The exact inverse below avoids separate large-d and small-d estimates.
-/

namespace QuantumSwitch.Accuracy.TwoSided.PermutationGram

noncomputable section

/-- Row of the Gram transform. The equality term has total weight d³,
other terms of the same parity weight d, and opposite-parity terms weight d². -/
def row (d : ℝ) (a b : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  ((d : ℂ) ^ 3 - d) * a i + d * (∑ j, a j) + (d : ℂ) ^ 2 * (∑ j, b j)

def denom (d : ℝ) : ℝ := d * (d ^ 2 - 1) * (d ^ 2 - 4)

theorem row_sum (d : ℝ) (a b : Fin 3 → ℂ) :
    (∑ j, row d a b j) = ((d : ℂ)^3 + 2 * d) * (∑ j, a j) +
      3 * (d : ℂ)^2 * (∑ j, b j) := by
  simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The diagonal, transposition and cycle entries of the inverse have
numerators d²−2, −d and 2 over one common denominator. -/
theorem inverse_identity (d : ℝ) (a b : Fin 3 → ℂ) (i : Fin 3) :
    (denom d : ℂ) * a i =
      ((d ^ 2 - 4 : ℝ) : ℂ) * row d a b i + 2 * (∑ j, row d a b j) -
        (d : ℂ) * (∑ j, row d b a j) := by
  rw [row_sum, row_sum, row, denom]
  push_cast
  ring

theorem denom_lower {d : ℝ} (hd : 3 ≤ d) : d ^ 5 / 3 ≤ denom d := by
  have hd2 : 9 ≤ d ^ 2 := by nlinarith only [hd]
  have hd0 : 0 ≤ d := by linarith
  calc
    d ^ 5 / 3 = d * (2 * d ^ 2 / 3) * (d ^ 2 / 2) := by ring
    _ ≤ d * (d ^ 2 - 1) * (d ^ 2 - 4) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hd0) ?_ (by positivity) ?_
      · linarith
      · linarith
      · exact mul_nonneg hd0 (by linarith)

private theorem sum_le {a : Fin 3 → ℂ} {B : ℝ} (ha : ∀ i, ‖a i‖ ≤ B) :
    ‖∑ i, a i‖ ≤ 3 * B := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i))

private theorem weighted_row {d M w : ℝ} (hd : 3 ≤ d) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (a b : Fin 3 → ℂ) (i : Fin 3)
    (hq : w * ‖row d a b i‖ ≤ d ^ 3 * M)
    (ha : w * ‖∑ j, row d a b j‖ ≤ 3 * d ^ 5 * M)
    (hb : w * ‖∑ j, row d b a j‖ ≤ 3 * d ^ 4 * M) :
    w * ‖a i‖ ≤ 30 * M := by
  have hpos : 0 < d := by linarith
  have hd2 : 0 ≤ d ^ 2 - 4 := by nlinarith only [hd]
  have hD := denom_lower hd
  have hDpos : 0 < denom d := lt_of_lt_of_le (by positivity) hD
  have h := congrArg norm (inverse_identity d a b i)
  have h' := h.le.trans ((norm_sub_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _))
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hDpos.le,
    Real.norm_of_nonneg hd2, Real.norm_of_nonneg hpos.le, Complex.norm_ofNat] at h'
  have hq' := mul_le_mul_of_nonneg_left hq hd2
  have hb' := mul_le_mul_of_nonneg_left hb hpos.le
  apply le_of_mul_le_mul_left _ hDpos
  calc
    denom d * (w * ‖a i‖) = w * (denom d * ‖a i‖) := by ring
    _ ≤ w * ((d ^ 2 - 4) * ‖row d a b i‖ + 2 * ‖∑ j, row d a b j‖ +
        d * ‖∑ j, row d b a j‖) := mul_le_mul_of_nonneg_left h' hw
    _ ≤ 10 * d ^ 5 * M := by
      linarith only [hq', ha, hb', show 0 ≤ d ^ 3 * M by positivity]
    _ ≤ denom d * (30 * M) := by
      linarith only [mul_le_mul_of_nonneg_right hD hM]

private theorem even_row {d M w : ℝ} (hd : 3 ≤ d) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hw2 : w ≤ d ^ 2) (a b : Fin 3 → ℂ) (i : Fin 3)
    (hq : w * ‖row d a b i‖ ≤ d ^ 3 * M)
    (ha : ‖∑ j, row d a b j‖ ≤ 3 * (d ^ 3 * M))
    (hb : ‖∑ j, row d b a j‖ ≤ 3 * (d ^ 2 * M)) :
    w * ‖a i‖ ≤ 30 * M := by
  refine weighted_row hd hM hw a b i hq ?_ ?_
  · refine (mul_le_mul hw2 ha (norm_nonneg _) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  · refine (mul_le_mul hw2 hb (norm_nonneg _) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)

/-- The asymmetry between the two 3-cycles is essential. The small
contraction of the forward cycle gains two powers of d, and the other
cycle gains one. The common factor 30 works for all d ≥ 3. -/
theorem coefficient_bounds {d M : ℝ} (hd : 3 ≤ d) (hM : 0 ≤ M)
    (a b : Fin 3 → ℂ)
    (hid : ‖row d a b 0‖ ≤ d ^ 3 * M)
    (hfwd : ‖row d a b 1‖ ≤ d * M)
    (hrev : ‖row d a b 2‖ ≤ d ^ 2 * M)
    (htrans : ∀ i, ‖row d b a i‖ ≤ d ^ 2 * M) :
    ‖a 0‖ ≤ 30 * M ∧ d ^ 2 * ‖a 1‖ ≤ 30 * M ∧ d * ‖a 2‖ ≤ 30 * M ∧
      ∀ i, d * ‖b i‖ ≤ 30 * M := by
  have hd0 : 0 ≤ d := by linarith
  have hd1 : 1 ≤ d := by linarith
  have hd12 : 1 ≤ d ^ 2 := by nlinarith only [hd]
  have hd22 : d ≤ d ^ 2 := by nlinarith only [hd]
  have hd23 : d ^ 2 ≤ d ^ 3 := by
    simpa only [pow_succ d 2, mul_one] using
      mul_le_mul_of_nonneg_left hd1 (sq_nonneg d)
  have ha : ‖∑ j, row d a b j‖ ≤ 3 * (d ^ 3 * M) := by
    apply sum_le
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with h | h | h <;> subst i
    · exact hid
    · exact hfwd.trans (mul_le_mul_of_nonneg_right (hd22.trans hd23) hM)
    · exact hrev.trans (mul_le_mul_of_nonneg_right hd23 hM)
  have hb := sum_le htrans
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using even_row hd hM zero_le_one hd12 a b 0
      (by simpa only [one_mul] using hid) ha hb
  · refine even_row hd hM (sq_nonneg d) le_rfl a b 1 ?_ ha hb
    exact (mul_le_mul_of_nonneg_left hfwd (sq_nonneg d)).trans (le_of_eq (by ring))
  · refine even_row hd hM hd0 hd22 a b 2 ?_ ha hb
    exact (mul_le_mul_of_nonneg_left hrev hd0).trans (le_of_eq (by ring))
  · intro i
    refine weighted_row hd hM hd0 b a i ?_ ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (htrans i) hd0).trans (le_of_eq (by ring))
    · refine (mul_le_mul_of_nonneg_left hb hd0).trans ?_
      have hp : 1 ≤ d ^ 2 := hd12
      linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * d ^ 3 * M by positivity)]
    · exact (mul_le_mul_of_nonneg_left ha hd0).trans (le_of_eq (by ring))

end

end QuantumSwitch.Accuracy.TwoSided.PermutationGram
