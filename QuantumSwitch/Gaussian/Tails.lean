import QuantumSwitch.Gaussian.Array

/-!
# Rectangular complex Gaussian estimates

The two sphere nets control the full operator norm. A single finer net
controls both extreme singular values of the adjoint at the natural scale.
-/

open MeasureTheory Matrix Real Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace QuantumSwitch.Gaussian

theorem op_tail (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
    {t : ℝ} (ht : 0 ≤ t) :
    (standard (I × J)).real {x | 2*t < ‖array x‖} ≤
      (9:ℝ)^(2*Fintype.card I + 2*Fintype.card J) * Real.exp (-t^2) := by
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 4)
  obtain ⟨r,hr⟩ := sphere_net J (by decide : 0 < 4)
  let bad := fun p : Vec I × Vec J =>
    {x : I × J → ℂ | t < ‖⟪p.1,action (array x) p.2⟫_ℂ‖}
  refine le_trans (union_bound (s := s ×ˢ r) bad ?_ (b := Real.exp (-t^2)) ?_) ?_
  · intro x h
    exact not_lt.mpr (net_bilinear hs hr (action (array x)) ht
      (fun u hu v hv => le_of_not_gt (h (u,v) (mem_product.mpr ⟨hu,hv⟩))))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact (test_tail (hs.unit p.1 h₁) (hr.unit p.2 h₂) ht).le
  rw [card_product,pow_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact_mod_cast Nat.mul_le_mul hs.size hr.size

theorem adjoint_tail (I J : Type) [Fintype I] [Fintype J] :
    (standard (I × J)).real {x | ¬∀ v : I → ℂ,
      (Fintype.card J:ℝ)/4 * lengthSq v ≤ lengthSq ((array x)ᴴ *ᵥ v) ∧
      lengthSq ((array x)ᴴ *ᵥ v) ≤ 4*(Fintype.card J:ℝ)*lengthSq v} ≤
      33^(2*Fintype.card I) * (2 * Real.exp (-(Fintype.card J:ℝ)/50)) := by
  classical
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 16)
  let bad := fun v : Vec I => {x : I × J → ℂ | ¬(3/4 * (Fintype.card J : ℝ) ≤
      lengthSq ((array x)ᴴ *ᵥ v.ofLp) ∧
      lengthSq ((array x)ᴴ *ᵥ v.ofLp) ≤ 5/4 * (Fintype.card J : ℝ))}
  refine le_trans (union_bound (s := s) bad ?_ (fun v hv => test_vector (hs.unit v hv) J)) ?_
  · intro x h
    apply not_not.mpr
    intro v
    simp only [lengthSq_norm]
    refine hs.stable (action (array x)ᴴ) (Nat.cast_nonneg _) ?_ (WithLp.toLp 2 v)
    intro y hy
    have h' := not_not.mp (h y hy)
    simp only [lengthSq_norm] at h'
    exact h'
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hs.size

end QuantumSwitch.Gaussian
