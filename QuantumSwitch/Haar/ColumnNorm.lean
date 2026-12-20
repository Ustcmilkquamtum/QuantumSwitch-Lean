import QuantumSwitch.Haar.Contraction
import QuantumSwitch.Haar.Gap

/-! # Energy of a contraction, using all ambient columns for the bound -/

open QIT Finset Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype K] (ι : K ↪ E)

omit [Nonempty E] in
theorem column_norm (V : Frame E) (v : E → ℂ) :
    ∑ z, ‖∑ a, -conj (V.val a z) * v a‖^2 = ∑ a, ‖v a‖^2 := by
  have hv : (fun z => ∑ a, -conj (V.val a z) * v a) = -(V.valᴴ *ᵥ v) := by
    funext z
    simp [Matrix.mulVec,dotProduct]
  have hu (g : E → ℂ) : ((∑ i, ‖g i‖^2 : ℝ) : ℂ) = star g ⬝ᵥ g := by
    simp [dotProduct,Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [hu (fun z => ∑ a, -conj (V.val a z) * v a),hu,hv,star_neg,neg_dotProduct,
    dotProduct_neg,neg_neg,star_mulVec,conjTranspose_conjTranspose,
    dotProduct_mulVec,vecMul_vecMul,show V.val * V.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp V.property,vecMul_one]

theorem mass_sum {A : Type} (s : Finset A) {F : A → Func E}
    (hF : ∀ a ∈ s, Continuous (F a)) :
    ∑ a ∈ s, mass (F a) = ∫ V, ∑ a ∈ s, ‖F a V‖^2 ∂unitaryHaarMeasure := by
  exact (integral_finsetSum s (f := fun a V => ‖F a V‖^2)
    (fun a ha => ((hF a ha).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

omit [Fintype K] in
theorem all_columns (f : E → Poly E K) :
    ∑ z, mass (fun V => ∑ a, strip ι a z (f a) V) = ∑ a, mass (evaluate ι (f a)) := by
  rw [mass_sum univ (F := fun z V => ∑ a, strip ι a z (f a) V)
    (fun z _ => (Regular.sum _ (F := fun a => strip ι a z (f a))
      (fun a _ => regular_strip _ _ _ _)).continuous),
    mass_sum univ (F := fun a => evaluate ι (f a)) (fun a _ => (regular_evaluate _ _).continuous)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact column_norm V (fun a => evaluate ι (f a) V)

theorem contraction_energy [DecidableEq K] (f : K → E → Poly E K) :
    (energy ι (contraction ι f) (contraction ι f)).re ≤
    ∑ i, ∑ a, mass (evaluate ι (f i a)) := by
  simp only [energy,Complex.re_sum,pairing_mass]
  refine sum_le_sum fun i _ => ?_
  rw [← all_columns]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (unused ι))
    (fun _ _ _ => mass_nonneg _))
  exact sum_congr rfl fun z hz => by rw [D_contraction ι f i hz]

end QuantumSwitch.Haar
