import QuantumSwitch.Stinespring.Applications.Petz.Recovery

/-!
# Petz recovery of the reference state for arbitrary finite channels

The inverse square root vanishes on the output kernel. The recovery map
has an explicit Kraus family and preserves trace on the output support.
The recovered reference is bounded above by the input state. Their equal
traces then give equality even when the reference is singular.
-/

namespace QuantumSwitch.Petz

open QIT Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] (σ : State T) (A : Channel T T)

def recoveryKraus (i : T × T) : CMatrix T :=
  σ.sqrtMatrix * (A.kraus i)ᴴ * inverse (A.applyState σ)

theorem recovery_kraus (X : CMatrix T) :
    recovery σ A X = MatrixMap.ofKraus (recoveryKraus σ A) X := by
  have hi : (inverse (A.applyState σ))ᴴ = inverse (A.applyState σ) :=
    (psdInvSqrt_isHermitian _ _).eq
  simp only [recovery,adjoint,MatrixMap.krausAdjoint,MatrixMap.ofKraus,
    LinearMap.coe_mk,AddHom.coe_mk,recoveryKraus,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,σ.sqrtMatrix_isHermitian.eq,hi,Matrix.sum_mul,
    Matrix.mul_sum,Matrix.mul_assoc]

theorem recovery_trace (X : CMatrix T) :
    (recovery σ A X).trace = (support (A.applyState σ) * X).trace := by
  have he := recovery_test σ A X 1
  rw [Matrix.one_mul,Matrix.mul_one,σ.sqrtMatrix_mul_self,trace_sandwich] at he
  exact he

theorem recovery_trace_support (X : CMatrix T)
    (hX : support (A.applyState σ) * X = X) : (recovery σ A X).trace = X.trace := by
  rw [recovery_trace,hX]

theorem support_le : support σ ≤ 1 := by
  have hh : (support σ)ᴴ = support σ := (psdInvSqrt_support_posSemidef σ.pos).isHermitian.eq
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - support σ)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,support_square,sub_self,sub_zero] at hp
  exact Matrix.le_iff.mpr hp

theorem adjoint_unital : adjoint A 1 = 1 := by
  apply MatrixMap.krausAdjoint_one_of_tracePreserving
  rw [← A.map_eq_ofKraus]
  exact A.tracePreserving

theorem recovery_reference : recovery σ A (A.applyState σ).matrix = σ.matrix := by
  let ω := A.applyState σ
  have hp : adjoint A (support ω) ≤ 1 :=
    (MatrixMap.krausAdjoint_mono A.kraus (support_le ω)).trans_eq (adjoint_unital A)
  have hd : (σ.matrix - recovery σ A ω.matrix).PosSemidef := by
    have hx := (Matrix.le_iff.mp hp).mul_mul_conjTranspose_same σ.sqrtMatrix
    rw [σ.sqrtMatrix_isHermitian.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      σ.sqrtMatrix_mul_self] at hx
    exact hx
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (Matrix.PosSemidef.trace_eq_zero_iff hd).mp
  rw [Matrix.trace_sub,recovery_trace_support σ A _ (support_mul ω),σ.trace_eq_one,
    ω.trace_eq_one,sub_self]

theorem unitary_reversed (U : ReferenceIsometry T T) (X : CMatrix T) :
    U.matrixᴴ * (Learning.unitary U).map X * U.matrix = X := by
  rw [unitary_map,conjugate,← Matrix.mul_assoc,← Matrix.mul_assoc,U.isometry,Matrix.one_mul,
    Matrix.mul_assoc,U.isometry,Matrix.mul_one]

theorem constant_no_inverse (x y : T) (hxy : x ≠ y) :
    ¬ ∃ R : Channel T T, ∀ ρ : State T,
      R.map ((Channel.replacer σ).map ρ.matrix) = ρ.matrix := by
  rintro ⟨R,hR⟩
  have hx := hR (basis x)
  have hy := hR (basis y)
  rw [Channel.replacer_map,State.trace_eq_one] at hx hy
  have he := congrFun (congrFun (hx.symm.trans hy) x) x
  simp [basis_matrix,Ne.symm hxy] at he

end

end QuantumSwitch.Petz
