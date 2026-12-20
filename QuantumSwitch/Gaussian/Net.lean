import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite nets in any norm on a finite-dimensional real vector space

The centers belong to the set being covered. This works for the operator
norm ball as well as for Hilbert space unit spheres.
-/

open Metric MeasureTheory Module Finset
open scoped ENNReal
noncomputable section
namespace QuantumSwitch.Gaussian

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem packing_bound [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (s : Finset X) {q : ℕ} (hq : 0 < q) (hu : ∀ x ∈ s, ‖x‖ ≤ 1)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (q : ℝ)⁻¹ < dist x y) :
    s.card ≤ (2*q+1)^finrank ℝ X := by
  let := FiniteDimensional.proper ℝ X
  let r : ℝ := (q : ℝ)⁻¹ / 2
  have hr : 0 < r := by unfold r; positivity
  have hdisj : Set.PairwiseDisjoint (s : Set X) (fun x => ball x r) := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    have h := hd x hx y hy hne
    change r + r ≤ dist x y
    unfold r
    linarith
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : X) (1 + r) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    rw [mem_ball,dist_zero_right]
    have h := norm_le_norm_sub_add z x
    rw [mem_ball,dist_eq_norm] at hz
    linarith only [h,hz,hu x hx]
  have hc := measureReal_mono (μ := μ) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hc
  have he : (1 + r) = (2*(q : ℝ)+1) * r := by
    have h : (q : ℝ) ≠ 0 := by positivity
    unfold r
    field_simp
  simp only [Measure.addHaar_real_ball_center,sum_const,nsmul_eq_mul,he] at hc
  have hs : μ.real (ball 0 ((2*(q : ℝ)+1) * r)) =
      (2*(q : ℝ)+1)^finrank ℝ X * μ.real (ball 0 r) := by
    rw [measureReal_def,Measure.addHaar_ball_mul_of_pos μ (0 : X) (by positivity),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hs] at hc
  have hv : 0 < μ.real (ball 0 r) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr hr)).ne' measure_ball_lt_top.ne
  exact_mod_cast le_of_mul_le_mul_right hc hv

theorem net (S : Set X) (hu : ∀ x ∈ S, ‖x‖ ≤ 1) {q : ℕ} (hq : 0 < q) :
    ∃ s : Finset X, s.card ≤ (2*q+1)^finrank ℝ X ∧ (∀ x ∈ s, x ∈ S) ∧
      ∀ x ∈ S, ∃ y ∈ s, ‖x-y‖ ≤ (q : ℝ)⁻¹ := by
  classical
  let := FiniteDimensional.proper ℝ X
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  let Good (s : Finset X) := (∀ x ∈ s, x ∈ S) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (q : ℝ)⁻¹ < dist x y
  have hcard (s : Finset X) (hs : Good s) :
      s.card ≤ (2*q+1)^finrank ℝ X :=
    packing_bound μ s hq (fun x hx => hu x (hs.1 x hx)) hs.2
  by_contra! h
  have aux (n : ℕ) : ∃ s, Good s ∧ n ≤ s.card := by
    induction n with
    | zero => exact ⟨∅,by simp [Good]⟩
    | succ n ih =>
      obtain ⟨s,hs,hn⟩ := ih
      obtain ⟨x,hx,hd⟩ := h s (hcard _ hs) hs.1
      have hnmem : x ∉ s := fun ht => by
        have h0 := hd x ht
        rw [sub_self,norm_zero] at h0
        exact (by positivity : 0 ≤ (q : ℝ)⁻¹).not_gt h0
      refine ⟨insert x s,⟨?_,?_⟩,by rw [card_insert_of_notMem hnmem]; omega⟩
      · simp only [forall_mem_insert]
        exact ⟨hx,hs.1⟩
      intro y hy z hz hne
      rcases mem_insert.mp hy with rfl | hys <;> rcases mem_insert.mp hz with rfl | hzs
      · contradiction
      · rw [dist_eq_norm]; exact hd z hzs
      · rw [dist_comm,dist_eq_norm]; exact hd y hys
      exact hs.2 y hys z hzs hne
  obtain ⟨s,hs,hl⟩ := aux ((2*q+1)^finrank ℝ X + 1)
  exact Nat.not_succ_le_self _ (hl.trans (hcard _ hs))

end QuantumSwitch.Gaussian
