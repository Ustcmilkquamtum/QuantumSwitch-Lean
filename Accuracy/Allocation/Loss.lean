import Accuracy.Allocation.AtCut
import Accuracy.Allocation.Predicted

/-! # Transfer from the returned flag to the stopped data coefficient -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {H : History} {C : Layout I T} {Q : SlotsMap I T H} {Z : CMatrix (Pair I)}
  {M N : ℕ} {p ε : ℝ} {c : Color}

def projected (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b₀ c : Color) (j : H.J) :=
  predicted C p b₀ c (a C Q c j) (b C Q c j) (g C Q c j)

theorem projected_bound (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hp : PhysicalProperties C Q Z M N p) (b₀ c : Color) :
    ∑ j, (moment I H j)^2 * mass (projected C Q p b₀ c j) ≤ 4096 * (N : ℝ) := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mass_predicted C h₀ h₁ b₀ c (inserted C Q 0 c j) (inserted C Q 1 c j))
    (sq_nonneg (moment I H j))).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (_^2) (2:ℝ),← Finset.mul_sum]
  unfold moment
  linarith [hp.inserted 0 c,hp.inserted 1 c,Nat.cast_nonneg (α := ℝ) N]

namespace PrefixTest
variable (P : PrefixTest Z c)

def ideal (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b₀ : Color) :=
  ∑ j, expect (P.atCut H j) (projected C Q p b₀ c j)

def flagEnergy (C : Layout I T) (Q : SlotsMap I T H) :=
  ∑ j, expect (liftX (P.atCut H j)) (g C Q c j)

def dataEnergy (C : Layout I T) (Q : SlotsMap I T H) :=
  ∑ j, expect (averaged (P.atCut H j)) (a C Q c j)

theorem approximate (hε : 0 ≤ ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) (b₀ : Color) :
    |P.energy C Q b₀ - P.ideal C Q p b₀| ≤ 98304 * (N : ℝ) * Real.sqrt ε := by
  exact weighted_change
    (U := fun j => I × H.P I j) (V := fun _ => Fin 2 × T) (M := P.atCut H)
    (X := inserted C Q b₀ c) (Y := inserted C Q b₀ c)
    (X' := projected C Q p b₀ c) (Y' := projected C Q p b₀ c)
    (moment_pos I H) (P.atCut_norm H) hε (Nat.cast_nonneg N)
    (ht.residual b₀ c) (ht.residual b₀ c) (projected_bound h₀ h₁ hp b₀ c)
    ((hp.inserted b₀ c).trans (by gcongr; norm_num))

omit [Nonempty I] in
theorem ideal_diff (h₁ : p ≤ 1) (C : Layout I T) (Q : SlotsMap I T H) :
    P.ideal C Q p 1 - P.ideal C Q p 0 = P.flagEnergy C Q - p * P.dataEnergy C Q := by
  rw [ideal,ideal,flagEnergy,dataEnergy,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => prediction_loss _ _ h₁ _ _ _ _

omit [Nonempty I] in
theorem flag_le (C : Layout I T) (Q : SlotsMap I T H) : earlyEnergy C Q Z c ≤ P.flagEnergy C Q :=
  Finset.sum_le_sum fun j _ => expect_mono (P.early_le H j) _

theorem loss (hε : 0 ≤ ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    earlyEnergy C Q Z c ≤ p * P.dataEnergy C Q + 294912 * (N : ℝ) * Real.sqrt ε := by
  have he := (abs_le.mp (P.cut hε ht hp)).2
  have ha := (abs_le.mp (P.approximate hε h₀ h₁ ht hp 0)).2
  have hb := (abs_le.mp (P.approximate hε h₀ h₁ ht hp 1)).1
  linarith [P.ideal_diff h₁ C Q,P.flag_le C Q]

end PrefixTest
end QuantumSwitch.Accuracy.Allocation
