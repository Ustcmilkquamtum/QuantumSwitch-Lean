import QuantumSwitch.Haar.Projection

/-! # Conjugate multiplication with vector-valued coefficients -/

open QIT MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K J : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
    [Fintype J] {n : ℕ} (ι : K ↪ E)

def vectorMass (F : J → Frame E → ℂ) :=
  ∫ V, ∑ j, ‖F j V‖^2 ∂unitaryHaarMeasure

theorem vector_projection (f : J → K → E → Poly E K) (hgap : Fintype.card K < Fintype.card E)
    (hf : ∀ j i a, (f j i a).IsHomogeneous n) :
    ∃ p : J → Poly E K, (∀ j, (p j).IsHomogeneous (n-1)) ∧ (n = 0 → ∀ j, p j = 0) ∧
      (∀ j q, pairing (evaluate ι q) (fun V => contraction ι (f j) V - evaluate ι (p j) V) = 0) ∧
      vectorMass (fun j V => contraction ι (f j) V - evaluate ι (p j) V) ≤
        1 / ((Fintype.card E : ℝ) - Fintype.card K) *
        ∑ i, ∑ a, vectorMass (fun j => evaluate ι (f j i a)) := by
  choose p hp hz ho he using fun j => conjugate_projection ι hgap (hf j)
  refine ⟨p,hp,fun h j => hz j h,ho,?_⟩
  have hg : 0 < (Fintype.card E : ℝ) - Fintype.card K :=
    sub_pos.mpr (by exact_mod_cast hgap)
  rw [one_div,le_inv_mul_iff₀ hg]
  have h := sum_le_sum (s := univ) fun j _ => he j
  rw [← mul_sum] at h
  change _ * (∑ j, mass (fun V => contraction ι (f j) V - evaluate ι (p j) V)) ≤
    ∑ j, ∑ i, ∑ a, mass (evaluate ι (f j i a)) at h
  rw [mass_sum _ (F := fun j V => contraction ι (f j) V - evaluate ι (p j) V)
    (fun j _ => (regular_contraction _ _).continuous.sub (regular_evaluate _ _).continuous),
    sum_comm (f := fun j i => ∑ a, mass (evaluate ι (f j i a)))] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun a _ =>
    mass_sum univ (F := fun j => evaluate ι (f j i a)) fun _ _ => (regular_evaluate _ _).continuous

end QuantumSwitch.Haar
