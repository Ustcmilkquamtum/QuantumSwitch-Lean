import Accuracy.Optimal.Precision.DirectedBell
import Accuracy.Optimal.Moments.Compression
import Accuracy.Optimal.Moments.Outside

/-! # Pulling back a finite directional readout along an isometric inclusion -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

namespace Readout
open Shared

variable {X : Register} {Y : Type} [Fintype Y] [DecidableEq Y]

def rays (J : Readout k X) : CMatrix (Fin k × X) :=
  ∑ j, ray (J.dir j) ⊗ₖ ((J.K j)ᴴ * J.K j)

theorem restrict {M : CMatrix (Fin k × Y)} {a : ℝ}
    (h : DirectionBell M a) (f : X → Y) (hf : Function.Injective f) :
    let g := Prod.map (id : Fin k → Fin k) f
    ∃ J : Readout k X, M.submatrix g g ≤ a • J.rays := by
  classical
  intro g
  obtain ⟨Ω,_,N,v,hv,hn,he⟩ := h
  let D (j : Ω) := (N j).submatrix id f
  have hd (j : Ω) : (D j)ᴴ * D j = ((N j)ᴴ * N j).submatrix f f := by
    ext x y
    simp [D,Matrix.mul_apply]
  have ht : ∑ j, (D j)ᴴ * D j = 1 := by
    ext x y
    have hh := congrArg (fun A => A (f x) (f y)) hn
    simpa only [hd,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.one_apply,hf.eq_iff] using hh
  let J : Readout k X :=
    ⟨Register.of Ω,fun _ => Register.of Y,D,ht.le,v,hv⟩
  refine ⟨J,?_⟩
  have hh : M.submatrix g g ≤
      (a • ∑ j, ray (v j) ⊗ₖ ((N j)ᴴ * N j)).submatrix g g :=
    Matrix.le_iff.mpr ((Matrix.le_iff.mp he).submatrix g)
  refine hh.trans_eq ?_
  change _ = a • ∑ j, ray (v j) ⊗ₖ ((D j)ᴴ * D j)
  ext ⟨x,u⟩ ⟨y,w⟩
  simp only [hd,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sum_apply,
    Matrix.kroneckerMap_apply,g,Prod.map,id_eq]

end Readout

end QuantumSwitch.Accuracy.Optimal.Precision
