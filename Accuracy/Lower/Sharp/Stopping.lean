import Accuracy.Lower.Sharp.Budget
import Accuracy.Lower.Sharp.Orders

/-!
# The full visible and private norm in (qubit-stopping)

The three amplitudes carry two, one and zero marks. The reserve is
summed over classical branches before the estimate is applied. This
proves the same bound for the ordered operator and its adjoint.
-/

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Sharp (ordered ordered_acts ordered_adjoint)
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder
open Plan

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

theorem stopped (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ)
    (x b v : X → ℂ) :
    ∑ k, weight (t.flow A e z x b v k) ≤
      reserve z (names A Ω).card (names (other A) Ω).card x b v := by
  induction t with
  | finish D U hu =>
    simpa [flow, base, once, twice, reserve, names, series] using (weight_channel U hu x).le
  | @query Y Ω s hs R next child ih =>
    have out (P : S → Bool) : s ∉ names P Ω := fun h => hs (names_sub _ _ h)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    cases h : A s
    · have h' : other A s = true := by simp [other, h]
      rw [names_skip A Ω h, names_insert (other A) Ω h',
        Finset.card_insert_of_notMem (out _)]
      refine le_trans ?_ (reserve_last z _ _ e x b v)
      refine Finset.sum_le_sum fun r _ => ?_
      simp only [flow_last child hs A h]
      exact ih _ _ _
    · have h' : other A s = false := by simp [other, h]
      rw [names_insert A Ω h, names_skip (other A) Ω h',
        Finset.card_insert_of_notMem (out _)]
      refine le_trans ?_ (reserve_first z _ _ e x b v)
      refine Finset.sum_le_sum fun r _ => ?_
      simp only [flow_first child hs A h]
      exact ih _ _ _
  | branch M U hu child ih =>
    rw [Fintype.sum_sigma, ← reserve_branch M U hu]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa only [flow, base, once, twice, joinK, ← Matrix.mulVec_mulVec] using
      ih i (U i k *ᵥ x) (U i k *ᵥ b) (U i k *ᵥ v)

theorem whole_bound (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (x : X) :
    ∑ y : Y, weight (ordered t A e *ᵥ line (t.base (probe A z)) x y) ≤
      density z ^ (names A Ω).card * ((names (other A) Ω).card * series z (names A Ω).card) := by
  have hx : weight (Pi.single x (1 : ℂ)) = 1 := by
    unfold weight
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have h := stopped t A e z 0 0 (Pi.single x 1)
  simp only [flow, Matrix.mulVec_zero, zero_add, Matrix.mulVec_single_one, reserve,
    hx, weight_zero, mul_one, mul_zero] at h
  simp only [ordered_acts t A e (probe A z) x, weight]
  rw [Finset.sum_comm]
  exact h

theorem ordered_bound (t : Plan c) (A : S → Bool) (e : Bool) {z : ℂ} (x : X)
    (hm : 0 < (names A Ω).card) (hz : ‖z‖ ≤ (Real.sqrt (names A Ω).card)⁻¹) :
    (∑ y : Y, weight (ordered t A e *ᵥ line (t.base (probe A z)) x y)) /
      density z ^ (names A Ω).card ≤
        9 * (names A Ω).card * ((names (other A) Ω).card:ℝ) := by
  have hd := pow_pos (density_pos z) (names A Ω).card
  rw [div_le_iff₀ hd, mul_comm _ (density z ^ _)]
  refine (whole_bound t A e z x).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  rw [mul_comm (9 * _)]
  exact mul_le_mul_of_nonneg_left (series_disk hm hz) (Nat.cast_nonneg _)

theorem adjoint_bound (t : Plan c) (A : S → Bool) {z : ℂ} (x : X)
    (hm : 0 < (names A Ω).card) (hz : ‖z‖ ≤ (Real.sqrt (names A Ω).card)⁻¹) :
    (∑ y : Y, weight ((ordered t A false)ᴴ *ᵥ line (t.base (probe A z)) x y)) /
      density z ^ (names A Ω).card ≤
        9 * (names A Ω).card * ((names (other A) Ω).card:ℝ) := by
  rw [ordered_adjoint]
  exact ordered_bound t A true x hm hz

end QuantumSwitch.Accuracy.Lower.FirstOrder
