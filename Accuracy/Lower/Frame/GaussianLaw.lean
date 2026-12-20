import Accuracy.Lower.Frame.GaussianCost
import Accuracy.Lower.Frame.PowerForm

/-!
# The circular Gaussian law for the frame estimate

For k ≥ 200 we keep the rows indexed by pairs among the first
floor(k/100) labels. Both the mass and the normalized trace test
have positive lower bounds independent of the circuit and of k.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian MeasureTheory

variable {h k : ℕ}

def Cutoff.law [NeZero k] (c : Cutoff h k) (hk : h ≤ k) :
    Law k (standard (Active h k)) gaussianCost where
  I := activeMask hk
  symm := symmetric_active hk
  region := Region h k
  Z x := pad hk (sampled x)
  P x := nullProjector (sampled x)
  S x := padScore hk (c.score x)
  w := c.w
  w_nonneg x := (c.bounds x).1
  w_integrable := c.regular.continuous.integrable_of_hasCompactSupport c.compact
  w_mass := c.mass
  w_off _ hx := image_eq_zero_of_notMem_tsupport (fun he => hx (c.support he))
  S_off x hx := by
    rw [padScore,c.score_off (fun he => hx (c.support he)),Matrix.zero_mul]
  realise _ hx := region_physical hk hx
  norm _ hx := hx.2.1.full.bound
  horizontal _ hx := pad_horizontal hk hx.2.1.full
  tr _ hx := active_trace hk hx.2.1.full
  ibp a p hp i := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hp
    simp only [score_active]
    exact c.ibp hk a p i
  cost _ := gaussianCost * k^5
  cost_positive _ := mul_pos gaussianCost_pos (pow_pos (by exact_mod_cast NeZero.pos k) _)
  cost_integrable := integrable_const _
  cost_bound p := by
    rw [score_product]
    exact score_bound gaussianCost_pos.le (c.cost_bound hk _) (c.cost_bound hk _)
  cost_mean := by simp

private theorem active_baseline (hk : h ≤ k) (h₁ : k ≤ 200*h) (h₂ : 100*h ≤ k)
    (hp : 0 < k) : 1/160000 ≤ baseline k (activeMask hk) := by
  have h₁' : (k:ℝ)/200 ≤ h := by
    have hx : (k:ℝ) ≤ 200*h := by exact_mod_cast h₁
    linarith
  have h₂' : 100*(h:ℝ) ≤ k := by exact_mod_cast h₂
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hp
  have ht : (k:ℝ)^2/2 ≤ (k:ℝ)^2 - (h:ℝ)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) h₂' 2,sq_nonneg (h:ℝ)]
  rw [baseline,active_card,Nat.cast_pow]
  calc
    _ = ((k:ℝ)⁻¹)^6 * ((k:ℝ)/200)^2 * ((k:ℝ)^2/2)^2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem gaussian_samples : Samples := by
  refine ⟨gaussianCost,1/160000,200,gaussianCost_pos.le,by norm_num,?_⟩
  intro k hk
  let h := k / 100
  have hh : h ≤ k ∧ k ≤ 200*h ∧ 100*h ≤ k := by unfold h; omega
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨c⟩ := exists_cutoff h k hk hh.2.2
  exact ⟨Sample h k,inferInstance,standard (Active h k),inferInstance,c.law hh.1,
    active_baseline hh.1 hh.2.1 hh.2.2 (by omega)⟩

theorem cubic_of_fixed (fixed : FixedQuarter) : CubicResult :=
  of_samples gaussian_samples fixed

theorem power_of_fixed (fixed : FixedQuarter) : PowerResult :=
  (cubic_of_fixed fixed).power

end QuantumSwitch.Accuracy.Lower.Frame
