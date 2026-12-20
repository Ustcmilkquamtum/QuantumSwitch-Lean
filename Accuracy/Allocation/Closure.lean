import Accuracy.Allocation.Loss
import Accuracy.Allocation.Moments

/-! # Closing the two-color response bound -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {H : History} {C : Layout I T} {Q : SlotsMap I T H} {Z : CMatrix (Pair I)}
  {M N : ℕ} {p ε : ℝ} {c : Color}

theorem dim_ge_one (I : Type) [Fintype I] [Nonempty I] : 1 ≤ dim I := by
  exact_mod_cast (show 1 ≤ Fintype.card (Pair I) from Fintype.card_pos)

theorem PrefixTest.data_bound (P : PrefixTest Z c)
    (h₀ : 0 ≤ p) (hm : M * p ≤ dim I)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    P.dataEnergy C Q ≤ 6000000000 * ((1 + M*p)/dim I) := by
  refine (Finset.sum_le_sum fun j _ => expect_scale (P.atCut_small H j)
    (a C Q c j)).trans ?_
  refine cap_sum (r := H.r) (m := H.m) (fun j => Nat.le_add_right _ _) (dim_ge_one I)
    (mul_nonneg (Nat.cast_nonneg M) h₀) hm (fun _ => mass_nonneg _) (ht.data c) ?_
  rw [← mul_assoc]
  exact hp.tilted c

theorem early_control (hε : 0 ≤ ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hm : M * p ≤ dim I) (hz : ‖Z‖ ≤ 1/2)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) (c : Color) :
    earlyEnergy C Q Z c ≤
      p * (6000000000 * ((1 + M*p)/dim I)) + 294912 * (N : ℝ) * Real.sqrt ε := by
  let P := prefixTest hz c
  exact (P.loss hε h₀ h₁ ht hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left (P.data_bound h₀ hm ht hp) h₀) le_rfl)

theorem total_control (hε : 0 ≤ ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hm : M * p ≤ dim I) (hz : ‖Z‖ ≤ 1/2)
    (ht : Tests C Q Z N p ε 65536) (hp : PhysicalProperties C Q Z M N p) :
    total C Q Z ≤ p * (6000000000 * ((1 + M*p)/dim I)) + 491520 * (N : ℝ) * Real.sqrt ε := by
  linarith [early_transfer hε hz ht hp,early_control hε h₀ h₁ hm hz ht hp 0,
    early_control hε h₀ h₁ hm hz ht hp 1]

theorem close {W : CMatrix (Pair I) → SlotsMap I T H}
    (hε : 0 ≤ ε) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hm : M * p ≤ dim I)
    (hf : factorized C W)
    (hw : ∀ Z, ‖Z‖ ≤ 1/2 → Tests C (W Z) Z N p ε 65536 ∧
      PhysicalProperties C (W Z) Z M N p) :
    p ≤ p * (6000000000 * ((1 + M*p)/dim I)) + 491520 * (N : ℝ) * Real.sqrt ε +
      1024 * (65536 * ((N:ℝ)^2 * ε + N * Real.sqrt ε)) :=
  response_ibp hf (by positivity) (fun Z hz => (hw Z hz).1.response)
    (fun Z hz => total_control hε h₀ h₁ hm hz (hw Z hz).1 (hw Z hz).2)

def γ : ℝ := 1 / 1000000000000

theorem γ_pos : 0 < γ := by norm_num [γ]
theorem γ_small : γ ≤ 1/4 := by norm_num [γ]

theorem obstruction {W : CMatrix (Pair I) → SlotsMap I T H}
    (hε : 0 ≤ ε) (h₀ : 0 < p) (h₁ : p ≤ 1) (hn : 1000000000000 ≤ dim I)
    (hm : M * p ≤ γ * dim I)
    (hf : factorized C W)
    (hw : ∀ Z, ‖Z‖ ≤ 1/2 → Tests C (W Z) Z N p ε 65536 ∧
      PhysicalProperties C (W Z) Z M N p) :
    γ * p < N * Real.sqrt ε := by
  have hd := dim_pos I
  have hm' : M * p ≤ dim I := hm.trans
    (mul_le_of_le_one_left hd.le (by linarith [γ_small]))
  have hb := close hε h₀.le h₁ hm' hf hw
  have he : 6000000000 * ((1 + M*p)/dim I) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    unfold γ at hm
    linarith
  by_contra! h
  have hk : (N:ℝ) * Real.sqrt ε ≤ 1 := h.trans
    ((mul_le_of_le_one_left h₀.le (by linarith [γ_small])).trans h₁)
  have hs := mul_le_of_le_one_right
    (show 0 ≤ (N:ℝ)*Real.sqrt ε from by positivity) hk
  rw [← sq,mul_pow,Real.sq_sqrt hε] at hs
  unfold γ at h
  linarith [mul_le_mul_of_nonneg_left he h₀.le]

end QuantumSwitch.Accuracy.Allocation
