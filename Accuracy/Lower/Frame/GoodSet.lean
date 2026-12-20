import Accuracy.Lower.Frame.Active
import QuantumSwitch.Gaussian.Tails

/-!
# Simultaneous Gaussian bounds in the two indexings

Use independent standard circular entries before multiplying by
1/(64k). The first exceptional event is measured on the realigned
array. Reindexing the same Gaussian sample preserves the law.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {h k : ℕ}

abbrev Sample (h k : ℕ) := Active h k → ℂ

def rearrange (h k : ℕ) : Active h k ≃ Rect h k × Rect h k where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def shell (x : Sample h k) := realign (Gaussian.array x)

def Good (h k : ℕ) : Set (Sample h k) :=
  {x | ‖shell x‖ ≤ 16 * k ∧ ∀ v : Pair h → ℂ,
    (k : ℝ)^2/4 * weight v ≤ weight ((Gaussian.array x)ᴴ *ᵥ v) ∧
      weight ((Gaussian.array x)ᴴ *ᵥ v) ≤ 4 * (k : ℝ)^2 * weight v}

theorem array_continuous {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] :
    Continuous (fun x : I × J → ℂ => Gaussian.array x) := by
  let L : (I × J → ℂ) →ₗ[ℂ] Matrix I J ℂ :=
    { toFun := Gaussian.array
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact L.continuous_of_finiteDimensional

private theorem exponent {q : ℕ} {a u : ℝ} (ha : 0 ≤ a) (hu : a*q+8 ≤ u) :
    a^q * Real.exp (-u) ≤ 1/8 := by
  have he : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  calc
    _ ≤ (Real.exp a)^q * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha he _) (Real.exp_pos _).le
    _ = Real.exp ((q:ℝ)*a-u) := by rw [← Real.exp_nat_mul,← Real.exp_add,sub_eq_add_neg]
    _ ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith only [hu])
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) (by linarith [Real.add_one_le_exp 8])

theorem shell_tail (h k : ℕ) (hk : 200 ≤ k) (hh : 100*h ≤ k) :
    (Gaussian.standard (Active h k)).real {x | 16 * (k:ℝ) < ‖shell x‖} ≤ 1/8 := by
  let s := {x : Rect h k × Rect h k → ℂ | 2*(8*(k:ℝ)) < ‖Gaussian.array x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const array_continuous.norm.measurable
  have hp := Gaussian.pull (Gaussian.reindex (rearrange h k)) hs
  rw [show 16 * (k:ℝ) = 2*(8*k) by ring]
  refine hp.le.trans ((Gaussian.op_tail (Rect h k) (Rect h k)
    (by positivity : 0 ≤ 8*(k:ℝ))).trans ?_)
  apply exponent (by norm_num)
  have hh' : 100*(h:ℝ) ≤ k := by exact_mod_cast hh
  have hk' : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  simp only [Rect,Fintype.card_prod,Fintype.card_fin]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_self_le_mul_self (by norm_num) hk']

theorem row_tail (h k : ℕ) (hk : 200 ≤ k) (hh : 100*h ≤ k) :
    (Gaussian.standard (Active h k)).real {x | ¬∀ v : Pair h → ℂ,
      (k:ℝ)^2/4 * weight v ≤ weight ((Gaussian.array x)ᴴ *ᵥ v) ∧
        weight ((Gaussian.array x)ᴴ *ᵥ v) ≤ 4 * (k:ℝ)^2 * weight v} ≤ 1/4 := by
  have he := Gaussian.adjoint_tail (Pair h) (Pair k)
  have hc (j : ℕ) : (Fintype.card (Pair j) : ℝ) = (j:ℝ)^2 := by simp [Pair,sq]
  rw [hc k] at he
  refine he.trans ?_
  rw [neg_div, mul_left_comm _ 2, show (1:ℝ)/4 = 2*(1/8) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exponent (by norm_num)
  have hh' : 100*(h:ℝ) ≤ k := by exact_mod_cast hh
  have hk' : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [Nat.cast_mul,hc]
  norm_num
  nlinarith only [mul_self_le_mul_self (by positivity) hh',
    mul_self_le_mul_self (by norm_num) hk']

theorem good_tail (h k : ℕ) (hk : 200 ≤ k) (hh : 100*h ≤ k) :
    (Gaussian.standard (Active h k)).real (Good h k)ᶜ ≤ 1/2 := by
  let S := {x : Sample h k | 16 * (k:ℝ) < ‖shell x‖}
  let T := {x : Sample h k | ¬∀ v : Pair h → ℂ,
      (k:ℝ)^2/4 * weight v ≤ weight ((Gaussian.array x)ᴴ *ᵥ v) ∧
        weight ((Gaussian.array x)ᴴ *ᵥ v) ≤ 4 * (k:ℝ)^2 * weight v}
  have hu : (Good h k)ᶜ ⊆ S ∪ T := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · exact Or.inr (fun ht => hx ⟨le_of_not_gt hs,ht⟩)
  refine (measureReal_mono hu (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le S T).trans ?_
  exact (add_le_add (shell_tail h k hk hh) (row_tail h k hk hh)).trans (by norm_num)

end QuantumSwitch.Accuracy.Lower.Frame
