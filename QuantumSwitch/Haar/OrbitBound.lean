import QuantumSwitch.Haar.OrbitMass

/-! # The uniform phased norm bound from input rotations -/

open QIT Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {I K R : Type} [Fintype I]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R] [Nonempty R]
  (ι : K ↪ K × R) {n m : I → ℕ} {F : I → Coeffs K R} {B : ℝ}

def meanCap (ι : K ↪ K × R) : ℝ :=
  ∫ X : Pairs (K × R), cap (cols ι X.1) (cols ι X.2) ∂law (K × R)

omit [Nonempty K] [Nonempty R] in
theorem rotated_inputs (X : Pairs (K × R)) (U : Pairs K) :
    ∃ Y : Pairs (K × R),
      cols ι X.1 * U.1.val = cols ι Y.1 ∧ cols ι X.2 * U.2.val = cols ι Y.2 := by
  obtain ⟨A,hA⟩ := right_extension ι U.1
  obtain ⟨B,hB⟩ := right_extension ι U.2
  exact ⟨(X.1*A,X.2*B),(hA _).symm,(hB _).symm⟩

theorem orbit_bound (hf : ∀ i a b, BiHom (n i) (m i) (F i a b))
    (hb : ∀ Y, ∑ i, sizeAt ι (F i) Y ≤ B) (X : Pairs (K × R))
    {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    (∫ U : Pairs K, productMass (fun i => twistAll (n i) (m i) (F i) z u)
        (cols ι X.1 * U.1.val) (cols ι X.2 * U.2.val) ∂law K) ≤
      cap (cols ι X.1) (cols ι X.2) * B := by
  let W := cols ι X.1
  let V := cols ι X.2
  let G := fun i => twistAll (n i) (m i) (F i) z u
  have hi : Integrable (fun U : Pairs K => productMass G (W*U.1.val) (V*U.2.val)) (law K) :=
    orbit_integrable _ (productMass_continuous G) W V
  refine (integral_mono hi ((ketMass_integrable W V G).const_mul (cap W V))
    (productMass_le G W V)).trans ?_
  rw [integral_const_mul,orbit_isometry W V hf hz hu]
  apply mul_le_mul_of_nonneg_left _ (cap_nonneg W V)
  refine (integral_mono (ketMass_integrable W V F) (integrable_const B) (fun U => ?_)).trans_eq
    (by simp)
  obtain ⟨Y,h₁,h₂⟩ := rotated_inputs ι X U
  change ketMass F (cols ι X.1 * U.1.val) (cols ι X.2 * U.2.val) ≤ B
  rw [h₁,h₂,full_ketMass]
  exact hb Y

theorem phased_bound (hf : ∀ i a b, BiHom (n i) (m i) (F i a b))
    (hb : ∀ Y, ∑ i, sizeAt ι (F i) Y ≤ B)
    {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    sqSum (fun t : I × R × R =>
      chain ι (twistAll (n t.1) (m t.1) (F t.1) z u) t.2.1 t.2.2) ≤ meanCap ι * B := by
  let G := fun i => twistAll (n i) (m i) (F i) z u
  exact (sqSum_chain ι G).trans_le
    (orbit_dominate ι (productMass G) cap (productMass_continuous G) cap_continuous B
      (fun X => orbit_bound ι hf hb X hz hu))

end QuantumSwitch.Haar
