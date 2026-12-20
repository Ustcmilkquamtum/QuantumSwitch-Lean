import Accuracy.Allocation.Test.Remainder

/-! # Averaging the data mismatch on both controls -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def variance (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b : Fin 2) (d : Color) :=
  ∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ‖deltaD C Q p b d i j w‖^2

omit [DecidableEq I] in
theorem avg_bound [Nonempty I] {X : I → H.J → ℝ} {r : ℝ} (hx : ∀ i, ∑ j, X i j ≤ r) :
    ∑ j, ∑ i, ‖bellScale I‖^2 * X i j ≤ r := by
  rw [swap_sum]
  simpa only [mul_sum] using avg_sq hx

omit [DecidableEq I] in
theorem residual_mass (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b₀ : Fin 2)
    (d : Color) :
    ∑ j, mass (inserted C Q b₀ d j - predicted C p b₀ d (a C Q d j) (b C Q d j)
      (g C Q d j)) =
    (∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ∑ y, ‖lost C Q b₀ d i j w y‖^2) +
    variance C Q p b₀ d +
    (∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ‖deltaS C Q b₀ d i j w‖^2) := by
  have hh (j : H.J) :
      mass (inserted C Q b₀ d j - predicted C p b₀ d (a C Q d j) (b C Q d j)
        (g C Q d j)) = ∑ i, ∑ w, ∑ y, ‖bellScale I‖^2 * (‖lost C Q b₀ d i j w y‖^2 +
          (if y = (b₀,C.D d i) then ‖deltaD C Q p b₀ d i j w‖^2 else 0) +
          (if y = (b₀,C.s) then ‖deltaS C Q b₀ d i j w‖^2 else 0)) := by
    rw [mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun y _ => residual_entry C Q p b₀ d i j w y
  simp only [hh,← mul_sum,sum_add_distrib,variance,sum_ite_eq',mem_univ,ite_true,mul_add]

theorem variance_control (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) [Nonempty I] (hp : 0 ≤ p)
    (d : Color) (hv : variance C Q p 0 d ≤ 32 * N * ε) :
    variance C Q p 1 d ≤ 96 * N * ε := by
  let X (i : I) (j : H.J) (w : H.P I j) :=
    decay p * amp C Q 0 d i j w (0,C.D d i) - amp C Q 1 d i j w (1,C.D d i)
  have h₁ (i : I) (j : H.J) (w : H.P I j) :
      ‖deltaD C Q p 1 d i j w‖^2 ≤ 2 * ‖deltaD C Q p 0 d i j w‖^2 +
        2 * ‖X i j w‖^2 := by
    have he : deltaD C Q p 1 d i j w = decay p * deltaD C Q p 0 d i j w - X i j w := by
      simp [deltaD,scale,X]
      ring
    rw [he]
    refine (sq_diff _ _).trans (add_le_add_left ?_ _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (decay_norm hp) (norm_nonneg _)).trans (by rw [one_mul])
  have h₂ : ∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ‖X i j w‖^2 ≤ 16 * N * ε :=
    avg_bound (H := H) fun i => data_agreement hs hQ hpos C hA hp d i
  have h₃ : variance C Q p 1 d ≤ 2 * variance C Q p 0 d +
      2 * (∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ‖X i j w‖^2) := by
    simp only [variance,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun w _ => ?_
    simpa only [mul_add,mul_left_comm,mul_assoc,mul_comm] using
      mul_le_mul_of_nonneg_left (h₁ i j w) (sq_nonneg ‖bellScale I‖)
  linarith

theorem residual_estimate [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hp : 0 ≤ p)
    (d : Color) (hv : variance C Q p 0 d ≤ 32 * N * ε) (b₀ : Fin 2) :
    ∑ j, mass (inserted C Q b₀ d j - predicted C p b₀ d (a C Q d j) (b C Q d j)
      (g C Q d j)) ≤ 128 * N * ε := by
  have hNε : 0 ≤ (N:ℝ) * ε := by
    have h := (show 0 ≤ variance C Q p 0 d by
      unfold variance
      positivity).trans hv
    linarith
  have hS : ∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ‖deltaS C Q b₀ d i j w‖^2 ≤
      16 * N * ε := by
    apply avg_bound (H := H)
    intro i
    fin_cases b₀
    · simp [deltaS]
      linarith
    · refine le_trans (le_of_eq ?_) (rest_agreement hs hQ hpos C hA d i)
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg (· ^ 2) (norm_sub_rev _ _)
  have hL : ∑ j, ∑ i, ‖bellScale I‖^2 * ∑ w, ∑ y, ‖lost C Q b₀ d i j w y‖^2 ≤
      16 * N * ε := avg_bound (H := H) (lost_bound hs hQ hpos C hA b₀ d)
  have hD : variance C Q p b₀ d ≤ 96 * N * ε := by
    fin_cases b₀
    · change variance C Q p 0 d ≤ _
      linarith
    · exact variance_control hs hQ hpos C hA hp d hv
  rw [residual_mass]
  linarith

end QuantumSwitch.Accuracy.Allocation.Test
