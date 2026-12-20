import Accuracy.Allocation.Physical.Weight
import Accuracy.Allocation.Physical.ObservedMass

/-! # Erasure moments for the three cut experiments -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {M N : ℕ} {p : ℝ} {C : Layout I T} {c : SwitchCircuit T M N}
  {H : History} {Q : SlotsMap I T H} {Z : CMatrix (Pair I)} {G : Tracks I T}

theorem sum_moment {J : Type} [Fintype J] (m : J → ℕ) {n : ℝ} (f : J → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hn : 1 ≤ n)
    (hm : M*p ≤ n) {B : ℝ} (h : ∑ j, weight M (m j) p (drift n) * f j ≤ B) :
    (∑ j, (1+(m j:ℝ)/n)^2 * f j) ≤ 1000 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1000))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (small_weight _ hp hp' hn hm) (hf j)

omit [DecidableEq I] [Nonempty I] in
theorem sum_tilt (C : Layout I T) (Q : SlotsMap I T H) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (e : Color) (h : (∑ j, mass (a C (rescaled M p Q) e j)) ≤ 8) :
    (∑ j, 2^(H.m j) * mass (a C Q e j)) ≤ 8 * Real.exp (8*M*p) := by
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← changeScale_two,data_scale,mass_coefficient _ _ _ _ (by norm_num),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tilt_weight M (H.m j) hp hp') (mass_nonneg _)

theorem dim_one (I : Type) [Fintype I] [Nonempty I] : 1 ≤ dim I := by
  unfold dim
  exact_mod_cast (show 1 ≤ Fintype.card (Pair I) from Fintype.card_pos)

theorem Expansion.small (h : Expansion C p c G) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hz : ‖Z‖ ≤ 1/2) :
    ∃ A : Channel T T, Subrealizes c A (changeScale M p (drift (dim I)) (record G Z)) := by
  obtain ⟨ha,hb,_⟩ := drift_le (dim_one I)
  exact ⟨channel (T := T) _ (boosted_normalized C hp hp' ha hb hz), h.subrealizes Z _ _ rfl⟩

omit [DecidableEq I] in
theorem moment_opened (C : Layout I T) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hm : (M:ℝ)*p ≤ dim I) {A : Channel T T}
    (h : Subrealizes c A (changeScale M p (drift (dim I)) Q)) (e : Color) :
    (∑ j, (1+(H.m j:ℝ)/dim I)^2 * mass (opened C Q e j)) ≤ 1000 * (N:ℝ) := by
  refine sum_moment _ _ (fun _ => mass_nonneg _) hp hp' (dim_one I) hm ?_
  have hd : 0 ≤ drift (dim I) := sq_nonneg _
  simpa only [opened_scale,mass_coefficient _ _ _ _ hd] using opened_bound h C e

omit [DecidableEq I] in
theorem moment_inserted (C : Layout I T) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hm : (M:ℝ)*p ≤ dim I) {A : Channel T T}
    (h : Subrealizes c A (changeScale M p (drift (dim I)) Q)) (b e : Color) :
    (∑ j, (1+(H.m j:ℝ)/dim I)^2 * mass (inserted C Q b e j)) ≤ 1000 * (N:ℝ) := by
  refine sum_moment _ _ (fun _ => mass_nonneg _) hp hp' (dim_one I) hm ?_
  have hd : 0 ≤ drift (dim I) := sq_nonneg _
  simpa only [inserted_scale,mass_coefficient _ _ _ _ hd] using inserted_bound h C b e

omit [DecidableEq I] in
theorem moment_replaced (C : Layout I T) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hm : (M:ℝ)*p ≤ dim I) {A : Channel T T}
    (h : Subrealizes c A (changeScale M p (drift (dim I)) Q)) (b : Color) :
    (∑ j, (1+(H.m j:ℝ)/dim I)^2 * mass (replacement C Q b j)) ≤ 1000 * (N:ℝ) := by
  refine sum_moment _ _ (fun _ => mass_nonneg _) hp hp' (dim_one I) hm ?_
  have hd : 0 ≤ drift (dim I) := sq_nonneg _
  simpa only [replacement_scale,mass_coefficient _ _ _ _ hd] using replacement_bound h C b

end QuantumSwitch.Accuracy.Allocation.Physical
