import QuantumSwitch.Gaussian.SquareMean

/-!
# A finite test for high moments of the Gaussian operator norm

At any fixed pair of unit vectors the exact scalar moment is p factorial.
For a moment proportional to the dimension, summation over the two nets
costs only an absolute constant after taking roots.
-/

open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def sampleTest (x : I × J → ℂ) (u : Vec I) (v : Vec J) :=
  ‖⟪u,action (array x) v⟫_ℂ‖

theorem test_integrable {u : Vec I} {v : Vec J} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p : ℕ) :
    Integrable (fun x => sampleTest x u v ^ (2*p)) (standard (I × J)) :=
  (test_scalar hu hv).integrable_comp_of_integrable (norm_moment_integrable p)

theorem mean_test {u : Vec I} {v : Vec J} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p : ℕ) :
    (∫ x, sampleTest x u v ^ (2*p) ∂standard (I × J)) = (p.factorial:ℝ) :=
  (pull_integral (test_scalar hu hv) (norm_moment_integrable p).aestronglyMeasurable).trans
    (norm_moment p)

theorem net_moment {s : Finset (Vec I)} {r : Finset (Vec J)}
    (hs : SphereNet 4 s) (hr : SphereNet 4 r) (x : I × J → ℂ) {p : ℕ} (hp : 0 < p) :
    ‖array x‖^(2*p) ≤ 4^p * ∑ u ∈ s, ∑ v ∈ r, sampleTest x u v ^ (2*p) := by
  let t := ∑ u ∈ s, ∑ v ∈ r, sampleTest x u v ^ (2*p)
  have ht : 0 ≤ t := by unfold t sampleTest; positivity
  have h (u) (hu : u ∈ s) (v) (hv : v ∈ r) : sampleTest x u v ^ (2*p) ≤ t := by
    refine (single_le_sum (f := fun b => sampleTest x u b ^ (2*p))
      (fun _ _ => by unfold sampleTest; positivity) hv).trans ?_
    exact single_le_sum (f := fun a => ∑ b ∈ r, sampleTest x a b ^ (2*p))
      (fun _ _ => by unfold sampleTest; positivity) hu
  by_cases hh : (s ×ˢ r).Nonempty
  · obtain ⟨⟨z,w⟩,hz,hm⟩ := exists_max_image _ (fun q => sampleTest x q.1 q.2) hh
    have hbound : ‖array x‖ ≤ 2 * sampleTest x z w :=
      net_bilinear hs hr (action (array x)) (norm_nonneg _) fun a ha b hb =>
        hm (a,b) (mem_product.mpr ⟨ha,hb⟩)
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound _).trans ?_
    rw [mul_pow,pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (h z (mem_product.mp hz).1 w (mem_product.mp hz).2)
      (by positivity)
  have hbound : ‖array x‖ ≤ 2*0 :=
    net_bilinear hs hr (action (array x)) le_rfl fun a ha b hb =>
      False.elim (hh ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩)
  rw [le_antisymm (by simpa using hbound : ‖array x‖ ≤ 0) (norm_nonneg _),
    zero_pow (by positivity : 2*p ≠ 0)]
  exact mul_nonneg (by positivity) ht

end QuantumSwitch.Gaussian
