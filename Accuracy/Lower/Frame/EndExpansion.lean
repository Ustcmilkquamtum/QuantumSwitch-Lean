import Accuracy.Lower.Frame.Returned

/-!
# Expanding the reference endpoint in matrix units
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {k n : ℕ} {C : Protocol k n}

def rawLinear (p : Pair k) : CMatrix (Fin k) →ₗ[ℂ] CMatrix (Pair k) where
  toFun := rawSignal p
  map_add' D E := by
    ext i j
    simp only [rawSignal, Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' a D := rawSignal_smul p a D

def Geometry.signalLinear (G : Geometry k) (c d : Bit) (p : Pair k) :
    CMatrix (Fin k) →ₗ[ℂ] CMatrix (Private k) where
  toFun := G.signal c d p
  map_add' D E := by
    have h : rawSignal p (D + E) = rawSignal p D + rawSignal p E :=
      map_add (rawLinear p) D E
    rw [Geometry.signal, h, Matrix.add_mul, Matrix.mul_add]
    rfl
  map_smul' a D := G.signal_smul c d p a D

theorem endpoint_corner (P : CMatrix (Pair k)) (a r : Fin k) :
    corner (endpoint P) a r = (k : ℂ)⁻¹ • ∑ l, part P l a r • unitEntry l := by
  ext i j
  simp [corner, endpoint, Matrix.sum_apply, unitEntry, part]

namespace Geometry

theorem end_expand (G : Geometry k) (c d : Bit) (p : Pair k) (P : CMatrix (Pair k)) :
    G.endOp c d p (endpoint P) =
      (k : ℂ)⁻¹ • ∑ l, (part P l ⊗ₖ G.signal c d p (unitEntry l)) := by
  ext ⟨a,i⟩ ⟨r,j⟩
  change G.signalLinear c d p (corner (endpoint P) a r) i j = _
  rw [endpoint_corner, map_smul, map_sum]
  simp only [map_smul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rfl

end Geometry

section General

variable {T X Y : Register} {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]
  {C : Comb T X Y n}

omit [DecidableEq R] in
def touchMatrix (s : Fin n) (v : Space C E R → ℂ) :
    CMatrix (R × E) →ₗ[ℂ] (Space C E R → ℂ) where
  toFun M := touch C s M v
  map_add' M N := by
    funext ⟨a,h,y⟩
    simp [touch_apply, add_mul, Finset.sum_add_distrib]
  map_smul' z M := by
    funext ⟨a,h,y⟩
    simp [touch_apply, Finset.mul_sum, mul_assoc]

theorem touch_tensor (s : Fin n) (M : CMatrix R) (N : CMatrix E) (v : Space C E R → ℂ) :
    touch C s (M ⊗ₖ N) v = refMap C E M (recordOp C R s N v) := by
  funext ⟨a,h,y⟩
  simp only [touch_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ref_apply,
    recordOp_apply, Finset.mul_sum, mul_assoc]

end General

theorem touch_end (G : Geometry k) (c d : Bit) (p : Pair k) (P : CMatrix (Pair k))
    (s : Fin n) (v : State C) :
    touch C s (G.endOp c d p (endpoint P)) v =
      (k : ℂ)⁻¹ • ∑ l, refMap C (Private k) (part P l)
        (recordOp C (Fin k) s (G.signal c d p (unitEntry l)) v) := by
  change touchMatrix s v _ = _
  rw [G.end_expand, map_smul, map_sum]
  apply congrArg ((k : ℂ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun l _ => touch_tensor s _ _ v

theorem touch_unit (G : Geometry k) (c d : Bit) (p l : Pair k) (s : Fin n) (v : State C) :
    touch C s (G.endOp c d p (withUnit (Fin k) l)) v =
      recordOp C (Fin k) s (G.signal c d p (unitEntry l)) v := by
  rw [G.end_unit]
  rfl

end QuantumSwitch.Accuracy.Lower.Frame
