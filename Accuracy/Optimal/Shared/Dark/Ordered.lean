import Accuracy.Optimal.Shared.Dark.Run

/-! # Two distinct insertions ordered by the last modified slot -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame

abbrev Changes (T : Register) (E : Type) (n k : ℕ) := Fin n → Pair k → E → CMatrix T

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]
  (C : Comb T X Y n) (v : X × R → ℂ) (b : Base T E n)
  {k : ℕ} (D J : Changes T E n k)

def early (t : Fin n) (m : Pair k) : Space C E R → ℂ :=
  ∑ s ∈ Finset.Iio t, run C v (update b.family s (D s m))

def late (t : Fin n) (m : Pair k) : Space C E R → ℂ :=
  ∑ s ∈ Finset.Iio t, run C v (update (update b.family s (D s m)) t (J t m))

def ordered : Space C E R → ℂ :=
  ∑ t, ∑ m, late C v b D J t m

theorem late_replace (t : Fin n) (m : Pair k) :
    (late C v b D J t m, early C v b D t m) ∈ replacement C R b t (J t m) := by
  rw [late,early,pair_sum]
  apply Submodule.sum_mem
  intro s hs
  apply run_replace
  intro j hj
  apply update_of_ne
  have ht : s < t := Finset.mem_Iio.mp hs
  exact ne_of_gt (lt_of_lt_of_le ht hj)

variable [Nonempty E] [NeZero k]
  (hv : weight v = 1)
  (hD : ∀ s, Bound (k : ℝ)⁻¹ (rowTable (D s)))
  (hzD : ∀ s m, innerStep (b.family s) (D s m) = 0)
  (hJ : ∀ s, Bound (k : ℝ)⁻¹ (rowTable (J s)))
  (hzJ : ∀ s m, innerStep (b.family s) (J s m) = 0)

omit [NeZero k] in
include hv hD hzD in
theorem early_le (t : Fin n) (m : Pair k) :
    weight (early C v b D t m) ≤ n * (k : ℝ)⁻¹ := by
  have hr (s : Fin n) (l : Pair k) :=
    run_replace C v b s (D s l) (A := b.family) (fun _ _ => rfl)
  rw [early,Base.sum_last (b := b) _ _ (fun s _ => replacement_last (hr s m) (hzD s m))]
  calc
    _ ≤ ∑ _s ∈ Finset.Iio t, (k : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro s _
      simpa only [run_weight,hv,mul_one] using
        single_estimate (hD s) (hr s) m
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((Finset.card_le_univ (Finset.Iio t)).trans_eq (Fintype.card_fin _))

include hv hD hzD hJ in
theorem late_le (t : Fin n) :
    weight (∑ m, late C v b D J t m) ≤ (n : ℝ) := by
  apply (row_estimate (hJ t) (late_replace C v b D J t)).trans
  calc
    _ ≤ (k : ℝ)⁻¹ * ∑ _m : Pair k, (n : ℝ) * (k : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => early_le C v b D hv hD hzD t m)
        (by positivity)
    _ = _ := by
      simp [Pair]
      have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
      field_simp [hk]

include hv hD hzD hJ hzJ in
theorem ordered_le : weight (ordered C v b D J) ≤ (n : ℝ)^2 := by
  unfold ordered
  rw [Base.sum_last (b := b)]
  · apply (Finset.sum_le_sum fun t _ => late_le C v b D J hv hD hzD hJ t).trans
    simp [pow_two]
  · intro t _
    exact Submodule.sum_mem _ fun m _ =>
      replacement_last (late_replace C v b D J t m) (hzJ t m)

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
