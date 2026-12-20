import Accuracy.Allocation.Response
import Accuracy.Allocation.Projection

/-! # Late cancellation survives projection onto the common sector -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {H : History} {C : Layout I T} {Q : SlotsMap I T H} {Z : CMatrix (Pair I)}
  {M N : ℕ} {p ε : ℝ}

def moment (I : Type) [Fintype I] (H : History) (j : H.J) : ℝ :=
  1 + (H.m j : ℝ) / dim I

theorem moment_pos (I : Type) [Fintype I] [Nonempty I] (H : History) (j : H.J) :
    0 < moment I H j := by
  have := dim_pos I
  unfold moment
  positivity

theorem over_moment (hz : ‖Z‖ ≤ 1/2) (H : History) (j : H.J) (s : Finset (Fin (H.m j))) :
    ‖over Z 0 1 s‖ ≤ 3 * moment I H j :=
  (over_bound hz _ _ _).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (moment_pos I H j).le)

theorem late_bound (hε : 0 ≤ ε) (hz : ‖Z‖ ≤ 1/2)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    |∑ j, pair (late (H.r j) (H.u j) Z) (h C Q 0 j) (h C Q 1 j)| ≤
      98304 * (N : ℝ) * Real.sqrt ε := by
  have hw := weighted_change
    (U := fun j => Record I (H.m j)) (V := fun _ => (Fin 2 × T) × I)
    (M := fun j => late (H.r j) (H.u j) Z)
    (X := opened C Q 0) (Y := opened C Q 1)
    (X' := fun j => restricted C 0 (opened C Q 0 j))
    (Y' := fun j => restricted C 1 (opened C Q 1 j))
    (moment_pos I H) (fun j => over_moment hz H j _) hε (Nat.cast_nonneg N)
    (ht.outside 0) (ht.outside 1)
    ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mass_restricted C 0 (opened C Q 0 j)) (sq_nonneg _)).trans
      ((hp.opened 0).trans (by gcongr; norm_num)))
    ((hp.opened 1).trans (by gcongr; norm_num))
  have he : ∑ j, pair (late (H.r j) (H.u j) Z) (opened C Q 0 j) (opened C Q 1 j) = 0 := by
    simp only [pair,← Complex.re_sum,hp.late,Complex.zero_re]
  rw [he,zero_sub,abs_neg] at hw
  simp only [h,pair,Matrix.mul_assoc,restricted_cross] at hw ⊢
  exact hw

theorem early_bound (hε : 0 ≤ ε) (hz : ‖Z‖ ≤ 1/2)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    |(∑ j, pair (over Z 0 1 (H.early j)) (h C Q 0 j) (h C Q 1 j)) -
      ∑ j, pair (over Z 0 1 (H.early j)) (g C Q 0 j) (g C Q 1 j)| ≤
      98304 * (N : ℝ) * Real.sqrt ε := by
  have hw := weighted_change
    (U := fun j => Record I (H.m j)) (V := fun _ => Pair I)
    (M := fun j => over Z 0 1 (H.early j))
    (X := h C Q 0) (Y := h C Q 1)
    (X' := fun j => shared (g C Q 0 j))
    (Y' := fun j => shared (g C Q 1 j))
    (moment_pos I H) (fun j => over_moment hz H j _) hε (Nat.cast_nonneg N)
    (ht.opened 0) (ht.opened 1)
    ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((mass_shared (g C Q 0 j)).le.trans (mass_flag C 0 (inserted C Q 1 0 j))) (sq_nonneg _)).trans
      ((hp.inserted 1 0).trans (by gcongr; norm_num)))
     ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mass_retained C (opened C Q 1 j)) (sq_nonneg _)).trans
      ((hp.opened 1).trans (by gcongr; norm_num)))
  simp only [pair,Matrix.mul_assoc,shared_cross] at hw ⊢
  exact hw

def earlyEnergy (C : Layout I T) (Q : SlotsMap I T H) (Z : CMatrix (Pair I)) (c : Color) :=
  ∑ j, expect (over Z c c (H.early j)) (g C Q c j)

theorem early_transfer (hε : 0 ≤ ε) (hz : ‖Z‖ ≤ 1/2)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    total C Q Z ≤ (earlyEnergy C Q Z 0 + earlyEnergy C Q Z 1) / 2 +
      196608 * (N : ℝ) * Real.sqrt ε := by
  have he (j : H.J) :
      over Z 0 1 (Finset.univ : Finset (Fin (H.m j))) =
      over Z 0 1 (H.early j) + late (H.r j) (H.u j) Z :=
    (Finset.sum_add_sum_compl (H.early j) _).symm
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    colors_pair Z (H.early j) (g C Q 0 j) (g C Q 1 j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have hsum : total C Q Z =
      (∑ j, pair (over Z 0 1 (H.early j)) (h C Q 0 j) (h C Q 1 j)) +
        ∑ j, pair (late (H.r j) (H.u j) Z) (h C Q 0 j) (h C Q 1 j) := by
    rw [total,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he j,pair,pair,pair,Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  rw [hsum,earlyEnergy,earlyEnergy]
  linarith [(abs_le.mp (late_bound hε hz ht hp)).2, (abs_le.mp (early_bound hε hz ht hp)).2]

end QuantumSwitch.Accuracy.Allocation
