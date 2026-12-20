import Accuracy.Lower.Frame.RecordOp

/-!
# Exposing the two endpoint actions

For a fixed middle-block index the early and late insertions act in
exactly the same way, apart from the factor one over k carried by the
closing insertion. This expansion will be used for adjoints, exchanges
of the two endpoint registers and the metric derivative.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped Kronecker ComplexConjugate

variable {k n : ℕ} {T X Y : Register} {C : Comb T X Y n}
  {R S U : Type} [Fintype R] [Fintype S] [Fintype U]
  [DecidableEq R] [DecidableEq S] [DecidableEq U]

namespace Geometry

def endOp (G : Geometry k) (c d : Bit) (p : Pair k)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (S × Private k) (R × Private k) ℂ :=
  Matrix.of fun i j => G.signal c d p (corner D i.1 j.1) i.2 j.2

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S] in
theorem end_corner (G : Geometry k) (c d : Bit) (p : Pair k)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (a : S) (r : R) :
    corner (G.endOp c d p D) a r = G.signal c d p (corner D a r) := rfl

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S] in
theorem end_adjoint (G : Geometry k) (c d : Bit) (p : Pair k)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) :
    (G.endOp c d p D)ᴴ = G.endOp d c p.swap Dᴴ := by
  ext ⟨r,e⟩ ⟨a,i⟩
  change (G.signal c d p (corner D a r))ᴴ e i = _
  rw [signal_adjoint]
  rfl

theorem end_unit (G : Geometry k) (c d : Bit) (p l : Pair k) (R : Type) [DecidableEq R] :
    G.endOp c d p (withUnit R l) =
      ((1 : CMatrix R) ⊗ₖ G.signal c d p (unitEntry l)) := by
  ext ⟨a,i⟩ ⟨r,j⟩
  by_cases ha : a = r <;> simp [endOp, withUnit_corner, ha]

theorem opening_expose (G : Geometry k) (c d : Bit) (I : Finset (Pair k))
    (s : Fin n) (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : Space C (Private k) R → ℂ) (p : Pair k) :
    expose C (Private k) S p (touch C s (G.opening c d I D) v) =
      if p ∈ I then touch C s (G.endOp c d p D) v else 0 := by
  funext ⟨a,h,y⟩
  change touch C s _ v ((p,a),h,y) = _
  by_cases hp : p ∈ I
  · rw [ite_eq_left hp, touch_corners, touch_corners]
    simp only [opening_corner, ite_eq_left hp, end_corner]
  · rw [touch_corners]
    simp [opening_corner, hp]

theorem closing_sum (G : Geometry k) (c d : Bit) (t : Fin n)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (w : Space C (Private k) (Block k R) → ℂ) :
    touch C t (G.closing c d D) w =
      (k : ℂ)⁻¹ • ∑ p, touch C t (G.endOp c d p D) (expose C (Private k) R p w) := by
  funext ⟨a,h,y⟩
  rw [touch_corners, Fintype.sum_prod_type, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [touch_corners, closing_corner, end_corner, Finset.mul_sum, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, expose, LinearMap.coe_mk, AddHom.coe_mk]

theorem both (B A : Geometry k) (c d : Bit) (I : Finset (Pair k)) (s t : Fin n)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (E : Matrix (U × Fin k) (S × Fin k) ℂ)
    (v : Space C (Private k) R → ℂ) :
    touch C t (A.closing c d E) (touch C s (B.opening c d I D) v) =
      (k : ℂ)⁻¹ • ∑ p ∈ I, touch C t (A.endOp c d p E) (touch C s (B.endOp c d p D) v) := by
  rw [closing_sum]
  simp only [opening_expose, apply_ite (touch _ _ _), map_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

end Geometry

namespace Location

variable {C : Comb (Wire k) X Y n}

theorem expand (B A : Location k n) (c d : Bit) (I : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (E : Matrix (U × Fin k) (S × Fin k) ℂ)
    (v : Space C (Private k) R → ℂ) :
    B.ordered A c d I D E v = ∑ t ∈ A.slots, ∑ s ∈ B.slots with s < t,
      (k : ℂ)⁻¹ • ∑ p ∈ I, touch C t (A.G.endOp c d p E)
        (touch C s (B.G.endOp c d p D) v) := by
  simp only [ordered, prior, first, map_sum, Geometry.both]

def orderMap (C : Comb (Wire k) X Y n) (B A : Location k n) (c d : Bit)
    (I : Finset (Pair k)) (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (E : Matrix (U × Fin k) (S × Fin k) ℂ) :
    (Space C (Private k) R → ℂ) →ₗ[ℂ] (Space C (Private k) U → ℂ) where
  toFun := B.ordered A c d I D E
  map_add' v w := by simp only [ordered, first, prior, map_add, Finset.sum_add_distrib]
  map_smul' a v := by simp only [ordered, first, prior, map_sum, map_smul, RingHom.id_apply, Finset.smul_sum]

end Location

theorem withUnit_adjoint (R : Type) [DecidableEq R] (l : Pair k) :
    (withUnit R l)ᴴ = withUnit R l.swap := by
  rw [withUnit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, unit_adjoint, withUnit]

end QuantumSwitch.Accuracy.Lower.Frame
