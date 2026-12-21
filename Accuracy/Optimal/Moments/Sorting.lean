import Accuracy.Optimal.Moments.Arrays
import Accuracy.Optimal.Moments.Envelope

/-! # Rearranging coefficient, memory and free indices -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

section
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] [Fintype K] in
theorem relabel_mul {A : Matrix I J ℂ} {B : Matrix K L ℂ} (f : K ≃ I) (g : L ≃ J)
    (he : ∀ i j, A (f i) (g j) = B i j) (v : J → ℂ) (i : K) :
    (A *ᵥ v) (f i) = (B *ᵥ (v ∘ g)) i := by
  rw [Matrix.mulVec,dotProduct,← g.sum_comp]
  simp only [he,Matrix.mulVec,dotProduct,Function.comp_apply]

theorem relabel_weight {A : Matrix I J ℂ} {B : Matrix K L ℂ} (f : K ≃ I) (g : L ≃ J)
    (he : ∀ i j, A (f i) (g j) = B i j) (v : J → ℂ) :
    weight (A *ᵥ v) = weight (B *ᵥ (v ∘ g)) := by
  rw [← weight_reindex f (A *ᵥ v)]
  simp only [relabel_mul f g he]

theorem relabel_energy {A : CMatrix I} {B : CMatrix K} (f : K ≃ I)
    (he : ∀ i j, A (f i) (f j) = B i j) (v : I → ℂ) :
    energy A v = energy B (v ∘ f) := by
  rw [energy,overlap,← f.sum_comp]
  simp only [energy,overlap,relabel_mul f f he,Function.comp_apply]

end

def regroup (k : ℕ) (X : Register) (H : Type) :
    (Fin k × X × H) ≃ (more k X × H) := (Equiv.prodAssoc _ _ _).symm

omit [Fintype H] [DecidableEq H] in
theorem regroup_entry (G : CMatrix H) (X : Register) (i j : Fin k × X × H) :
    liftOp (more k X) G (regroup k X H i) (regroup k X H j) =
      ((1 : CMatrix (Fin k)) ⊗ₖ liftOp X G) i j := by
  by_cases h : i.1 = j.1 <;> simp [liftOp,regroup,Matrix.one_apply,h]

namespace WordAct
variable (R : WordAct (Data k) H)

theorem tower_weight (a b : Bit) (r : Bool) (v : more k X × H → ℂ) :
    weight (R.tower X a b r *ᵥ v) =
      weight ((R.left X).grid a b r *ᵥ (v ∘ regroup k X H)) :=
  relabel_weight (regroup k X H) (regroup k X H) (A := R.tower X a b r)
    (B := (R.left X).grid a b r) (fun _ _ => rfl) _

theorem column_weight (a b : Bit) (v : X × H → ℂ) :
    weight (R.column X a b *ᵥ v) =
      ∑ i, ∑ j, weight (liftOp X (R.unit (a,i) (b,j)) *ᵥ v) := by
  simp only [weight,Fintype.sum_prod_type,column,Matrix.mulVec,dotProduct,Matrix.of_apply]

end WordAct

end QuantumSwitch.Accuracy.Optimal.Moments
