import QuantumSwitch.Haar.SwapTwirl

/-!
# The average pullback of the output swap

For a single Haar isometry the environment and data contractions have
traces proportional to the corresponding dimensions. The coefficients
are kept explicit for the purity estimate.
-/

open QIT Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Swap

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    [Nonempty K] [Nonempty R]

def average (a b c d : K × R) : ℂ :=
  ∑ y : K × R, ∑ x : K × R, pairing (mon x y a b)
    (mon (y.1,x.2) (x.1,y.2) c d)

theorem first (b d : K × R) :
    ∑ y : K × R, ∑ x : K × R, δ x (y.1,x.2) * singlePair y (x.1,y.2) b d =
      (Fintype.card R : ℂ) * δ b d := by
  rw [← single_sum b d,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨u,i⟩ _
  rw [Fintype.sum_prod_type_right]
  simp [δ,ite_mul]

theorem second (b c : K × R) :
    ∑ y : K × R, ∑ x : K × R, δ x (x.1,y.2) * singlePair y (y.1,x.2) b c =
      (Fintype.card K : ℂ) * δ b c := by
  rw [← single_sum b c,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨u,i⟩ _
  rw [Fintype.sum_prod_type]
  simp [δ,ite_mul]

theorem twirl (a b c d : K × R) :
    (Fintype.card K : ℂ) * Fintype.card R * average a b c d + average b a c d =
      Fintype.card R * (δ a c * δ b d) + Fintype.card K * (δ a d * δ b c) := by
  calc
    _ = ∑ y : K × R, ∑ x : K × R,
        (δ a c * (δ x (y.1,x.2) * singlePair y (x.1,y.2) b d) +
          δ a d * (δ x (x.1,y.2) * singlePair y (y.1,x.2) b c)) := by
      simp only [← contracted a b c d,Fintype.card_prod,Nat.cast_mul,
        Finset.sum_add_distrib,← Finset.mul_sum,average]
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,first,second]
      ring

def alpha (k r : ℝ) : ℝ := k * (r^2 - 1)/(k^2*r^2-1)
def beta (k r : ℝ) : ℝ := r * (k^2 - 1)/(k^2*r^2-1)

theorem denom {k r : ℝ} (hk : 1 ≤ k) (hr : 2 ≤ r) : 0 < k^2*r^2-1 := by
  rw [← mul_pow]
  have ha : 2 ≤ k*r := hr.trans (le_mul_of_one_le_left (by linarith) hk)
  nlinarith

theorem bounds {k r : ℝ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    0 ≤ alpha k r ∧ alpha k r ≤ 1/k ∧ 0 ≤ beta k r ∧ beta k r ≤ 1/r := by
  have hd := denom hk hr
  have h1 : 1 ≤ k^2 := by nlinarith
  have h2 : 1 ≤ r^2 := by nlinarith
  have hkp : 0 < k := by linarith
  have hrp : 0 < r := by linarith
  unfold alpha beta
  refine ⟨div_nonneg (mul_nonneg hkp.le (sub_nonneg.mpr h2)) hd.le,?_,
    div_nonneg (mul_nonneg hrp.le (sub_nonneg.mpr h1)) hd.le,?_⟩
  · rw [div_le_div_iff₀ hd hkp]
    linarith
  · rw [div_le_div_iff₀ hd hrp]
    linarith

theorem formula {k r : ℝ} (hk : 1 ≤ k) (hr : 2 ≤ r) {u v x y : ℂ}
    (h₁ : (k:ℂ)*r*u+v = r*x + k*y) (h₂ : (k:ℂ)*r*v+u = r*y+k*x) :
    u = (alpha k r : ℂ)*x + (beta k r : ℂ)*y := by
  have hd : (k:ℂ)^2 * (r:ℂ)^2 - 1 ≠ 0 := by exact_mod_cast (denom hk hr).ne'
  unfold alpha beta
  push_cast
  field_simp
  linear_combination (k:ℂ) * r * h₁ - h₂

theorem average_eq (a b c d : K × R) (hr : 2 ≤ Fintype.card R) :
    average a b c d =
      (alpha (Fintype.card K) (Fintype.card R) : ℂ) * (δ a c * δ b d) +
      (beta (Fintype.card K) (Fintype.card R) : ℂ) * (δ a d * δ b c) := by
  have hk : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  apply formula hk (by exact_mod_cast hr) (v := average b a c d)
  · simpa only [Complex.ofReal_natCast] using twirl a b c d
  · simpa only [Complex.ofReal_natCast,mul_comm (δ b c),mul_comm (δ b d)]
      using twirl b a c d

end QuantumSwitch.Haar.Swap
