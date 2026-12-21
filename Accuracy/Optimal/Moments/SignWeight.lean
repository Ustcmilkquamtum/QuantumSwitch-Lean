import Accuracy.Optimal.Moments.SignMark

/-! # Bounding a selected sum at unchanged cost by averaging the two signs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

def erase {T : Type} : (Tape k q × T → ℂ) →ₗ[ℂ] (Tape k q × T → ℂ) where
  toFun v x := star (tint I x.1) * v x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem erased {T : Type} [Fintype T] (v : Tape k q × T → ℂ) :
    weight (erase I v) = weight v := by
  change weight (fun x => star (tint I x.1) * v x) = _
  simp only [weight,norm_mul,norm_star,tint_norm,one_mul]

theorem erased_memory {T D : Type} [Fintype T] (N : Matrix D T ℂ)
    (v : Tape k q × T → ℂ) :
    ((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ erase I v =
      erase I (((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ v) := by
  funext x
  change _ = star (tint I x.1) * _
  rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ * (star (tint I y.1) * v y) = _
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply]
  by_cases h : x.1 = y.1
  · rw [h]; ring
  simp [h]

theorem section_vector (x i j : Fin k) (v : Fin k → ℂ) (hne : c ≠ e)
    (u : Tape k q × X → ℂ) :
    (2:ℂ) • (sectionOp I X c e x v i j *ᵥ u) =
      totalMark q X c e x v i j *ᵥ u + erase I (totalMark q X c e x v i j *ᵥ color I u) := by
  funext a
  change 2 * _ = _ + star (tint I a.1) * _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,color]
  exact Finset.sum_congr rfl fun b _ => by
    rw [← mul_assoc,section_entry I x i j v hne]
    ring

theorem mean_le {u v w : Tape k q × X → ℂ} (h : (2:ℂ) • u = v + erase I w)
    (N : Matrix Y X ℂ) :
    2 * weight (((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ u) ≤
      weight (((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ v) +
      weight (((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ w) := by
  let B := (1 : CMatrix (Tape k q)) ⊗ₖ N
  have hh := congrArg (B *ᵥ ·) h
  rw [Matrix.mulVec_smul,Matrix.mulVec_add,erased_memory] at hh
  have ht := weight_add_le (B *ᵥ v) (erase I (B *ᵥ w))
  rw [← hh,weight_scale,erased,Complex.norm_ofNat] at ht
  change 2 * weight (B *ᵥ u) ≤ weight (B *ᵥ v) + weight (B *ᵥ w)
  linarith only [ht]


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
