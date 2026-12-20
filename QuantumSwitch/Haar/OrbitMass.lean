import QuantumSwitch.Haar.OrbitNorm

/-! # Right-orbit averaging preserves the total mass of a phased family -/

open QIT Finset Matrix MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {I E K R : Type} [Fintype I] [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype R] [DecidableEq R]

theorem sqSum_integral (F : I → Cont E) :
    sqSum F = ∫ X, ∑ i, ‖F i X‖^2 ∂law E := by
  simp only [sqSum,embedL_sq]
  exact (integral_finsetSum univ (f := fun i X => ‖F i X‖^2)
    (fun i _ => pair_integrable ((F i).continuous.norm.pow 2))).symm

omit [DecidableEq R] in
theorem orbit_apply (W V : StiefelArray K R) (p : BiPoly (K × R) K) (U : Pairs K) :
    (orbit W).two (orbit V) p U = bvalue (W * U.1.val) (V * U.2.val) p := by
  have he (A : StiefelArray K R) (T : Frame K) : (orbit A).sample T = A * T.val := by
    ext a i
    exact value_X _ _ _
  rw [Model.two_apply,he,he]

def orbitKet (W V : StiefelArray K R) (F : I → Coeffs K R) (t : I × K × K) : Cont K :=
  (orbit W).two (orbit V) (F t.1 t.2.1 t.2.2)

omit [DecidableEq R] in
theorem ketMass_integrable (W V : StiefelArray K R) (F : I → Coeffs K R) :
    Integrable (fun U : Pairs K => ketMass F (W * U.1.val) (V * U.2.val)) (law K) := by
  have h : Continuous (fun U : Pairs K =>
      ∑ t, ‖orbitKet W V F t U‖^2) :=
    continuous_finsetSum _ fun t _ => (orbitKet W V F t).continuous.norm.pow 2
  simpa only [orbitKet,Fintype.sum_prod_type,orbit_apply,ketMass,ket,lengthSq] using pair_integrable h

omit [DecidableEq R] in
theorem ketMass_mean (W V : StiefelArray K R) (F : I → Coeffs K R) :
    (∫ U : Pairs K, ketMass F (W * U.1.val) (V * U.2.val) ∂law K) =
      sqSum (orbitKet W V F) := by
  rw [sqSum_integral]
  simp only [orbitKet,Fintype.sum_prod_type,orbit_apply,ketMass,ket,lengthSq]

variable {n m : I → ℕ} {F : I → Coeffs K R}

theorem orbit_isometry (W V : StiefelArray K R)
    (hf : ∀ i a b, BiHom (n i) (m i) (F i a b))
    {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    (∫ U : Pairs K, ketMass (fun i => twistAll (n i) (m i) (F i) z u)
      (W * U.1.val) (V * U.2.val) ∂law K) =
    ∫ U : Pairs K, ketMass F (W * U.1.val) (V * U.2.val) ∂law K := by
  rw [ketMass_mean,ketMass_mean]
  exact sum_congr rfl fun t _ => congrArg (fun x : ℝ => x^2)
    (norm_twist (orbit W) (orbit V) (hf t.1 t.2.1 t.2.2) hz hu)

variable [Nonempty R] (ι : K ↪ K × R)

theorem sqSum_chain (F : I → Coeffs K R) :
    sqSum (fun t : I × R × R => chain ι (F t.1) t.2.1 t.2.2) =
      ∫ X : Pairs (K × R), productMass F (cols ι X.1) (cols ι X.2) ∂law (K × R) := by
  rw [sqSum_integral]
  simp only [chain_product,Fintype.sum_prod_type,productMass,lengthSq]

theorem full_ketMass (F : I → Coeffs K R) (X : Pairs (K × R)) :
    ketMass F (cols ι X.1) (cols ι X.2) = ∑ i, sizeAt ι (F i) X := by
  simp only [sizeAt_eq,ketMass]

end QuantumSwitch.Haar
