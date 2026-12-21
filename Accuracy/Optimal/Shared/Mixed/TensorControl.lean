import Accuracy.Optimal.Shared.Mixed.Chart

/-! # The matrix of derivatives on a product of two coefficient families -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E T U : Type} [Fintype E] [Fintype T] [Fintype U]
  [DecidableEq T] [DecidableEq U] {n m : ℕ}

def productGen (G : E → E → CMatrix T) (J : E → E → CMatrix U) (i j : E) :=
  G i j ⊗ₖ (1 : CMatrix U) + (1 : CMatrix T) ⊗ₖ J i j

theorem tensor_control {G : E → E → CMatrix T} {J : E → E → CMatrix U}
    (hg : Control n G) (hj : Control m J) : Control (n+m) (productGen G J) := by
  classical
  intro I _ h t ht hp hr
  let e : I × T × U ≃ (I × T) × U := (Equiv.prodAssoc I T U).symm
  let f : I × T × U ≃ (I × U) × T :=
    (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm T U)).trans (Equiv.prodAssoc I U T).symm
  let A := Matrix.of fun x y => (stack h G ⊗ₖ (1 : CMatrix U)) (e x) (e y)
  let B := Matrix.of fun x y => (stack h J ⊗ₖ (1 : CMatrix T)) (f x) (f y)
  have he : stack h (productGen G J) = A + B := by
    ext ⟨i,x,y⟩ ⟨j,r,s⟩
    simp only [A,B,e,f,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
      Equiv.prodComm_apply,Prod.swap,Equiv.prodAssoc_symm_apply,stack,Matrix.of_apply,
      Matrix.kroneckerMap_apply,Matrix.add_apply,productGen,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hA : Bound ((n*t)^2) A := (hg h ht hp hr).tensor_right.permute e e
  have hB : Bound ((m*t)^2) B := (hj h ht hp hr).tensor_right.permute f f
  rw [he]
  refine (Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [Nat.cast_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA.norm_le (by positivity))
    (hB.norm_le (by positivity)))

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
