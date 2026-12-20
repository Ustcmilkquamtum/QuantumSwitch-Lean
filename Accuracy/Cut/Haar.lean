import Accuracy.Cut.Axes
import Accuracy.Score.Purification
import QuantumSwitch.Gaussian.RadialMean
import QuantumSwitch.Stinespring.Yoshida.Grouped

/-!
# First Haar moment, the Bell integral and a spectator register

These identities use normalized Haar measure. In particular the Bell
projection test is dimension independent even on an unbounded memory.
-/

open Matrix QIT MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype Z] [DecidableEq Z]

def orbit (X : CMatrix I) (U : Matrix.unitaryGroup I ℂ) := U.val * X * U.valᴴ

theorem orbit_integrable (X : CMatrix I) : Integrable (orbit X) unitaryHaarMeasure := by
  have hc : Continuous (orbit X) :=
    (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem first_twirl (X : CMatrix I) :
    ∫ U, orbit X U ∂unitaryHaarMeasure = X.trace • mixed I := by
  have hi := orbit_integrable X
  have hc (V : Matrix.unitaryGroup I ℂ) :
      Commute V.val (∫ U, orbit X U ∂unitaryHaarMeasure) := by
    apply (commute_unitary_iff_star_left_conjugate V.property).mpr
    have he := integral_mul_left_eq_self (μ := unitaryHaarMeasure) (orbit X) (star V)
    have h (U : Matrix.unitaryGroup I ℂ) : orbit X (star V * U) =
        V.valᴴ * orbit X U * V.val := by
      change (V.valᴴ * U.val) * X * (V.valᴴ * U.val)ᴴ = _
      simp [orbit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [h] at he
    rw [integral_mul_const_of_integrable (hi.const_mul V.valᴴ),
      integral_const_mul_of_integrable hi] at he
    exact he
  obtain ⟨c,hc⟩ := Gaussian.scalar_of_unitary hc
  have ht : (∫ U, orbit X U ∂unitaryHaarMeasure).trace = X.trace := by
    let L := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
    change L (∫ U, orbit X U ∂unitaryHaarMeasure) = _
    rw [← L.integral_comp_comm hi]
    have he (U : Matrix.unitaryGroup I ℂ) : L (orbit X U) = X.trace := by
      change (orbit X U).trace = _
      rw [orbit,Matrix.trace_mul_cycle,unitary_left,Matrix.one_mul]
    simp [he]
  rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at ht
  rw [hc, ← ht, mixed, ← real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    smul_smul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    mul_one]

theorem first_moment (i j a b : I) :
    (∫ U : Matrix.unitaryGroup I ℂ, U.val i j * conj (U.val a b) ∂unitaryHaarMeasure) =
      if i = a ∧ j = b then (Fintype.card I : ℂ)⁻¹ else 0 := by
  have he (U : Matrix.unitaryGroup I ℂ) :
      orbit (Matrix.single j b (1 : ℂ)) U i a = U.val i j * conj (U.val a b) := by
    simp [orbit, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, ite_and]
  simp_rw [← he]
  rw [← Yoshida.entry_integral (orbit_integrable _),first_twirl]
  by_cases hj : j = b
  · subst j
    simp [mixed,← real_smul,Matrix.one_apply]
  · simp [hj]

def pairUnitary (U : Matrix.unitaryGroup I ℂ) : CMatrix (I × I) :=
  U.valᴴᵀ ⊗ₖ U.val

theorem pair_integrable :
    Integrable (pairUnitary (I := I)) unitaryHaarMeasure := by
  have hc : Continuous (pairUnitary (I := I)) := by
    apply continuous_matrix
    intro i j
    exact ((continuous_subtype_val.matrix_elem i.1 j.1).star).mul
      (continuous_subtype_val.matrix_elem i.2 j.2)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bell_integral :
    (∫ U : Matrix.unitaryGroup I ℂ, pairUnitary U ∂unitaryHaarMeasure) =
      ket (1 : CMatrix I) * (ket (1 : CMatrix I))ᴴ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  rw [Yoshida.entry_integral pair_integrable]
  have he (U : Matrix.unitaryGroup I ℂ) :
      pairUnitary U (i,j) (a,b) = U.val j b * conj (U.val i a) := mul_comm _ _
  simp_rw [he]
  rw [first_moment]
  have hsq : (root I : ℂ)⁻¹ * (root I : ℂ)⁻¹ = (Fintype.card I : ℂ)⁻¹ := by
    rw [← _root_.mul_inv, ← sq]
    congr 1
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  by_cases hj : j = i <;> by_cases hb : b = a <;>
    simp [ket,kappa,Matrix.mul_apply,Matrix.one_apply,hj,hb,hsq] <;> grind

def orbitRef (X : CMatrix (I × Z)) (U : Matrix.unitaryGroup I ℂ) :=
  (U.val ⊗ₖ (1 : CMatrix Z)) * X * (U.val ⊗ₖ (1 : CMatrix Z))ᴴ

theorem orbitRef_integrable (X : CMatrix (I × Z)) :
    Integrable (orbitRef X) unitaryHaarMeasure := by
  have h : Continuous (fun U : Matrix.unitaryGroup I ℂ => U.val ⊗ₖ (1 : CMatrix Z)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_subtype_val.matrix_elem i.1 j.1).mul continuous_const
  have hc : Continuous (orbitRef X) := (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ref_twirl (X : CMatrix (I × Z)) :
    ∫ U, orbitRef X U ∂unitaryHaarMeasure = mixed I ⊗ₖ partialTraceA X := by
  ext ⟨i,z⟩ ⟨j,w⟩
  let L : CMatrix I := Matrix.of fun i j => X (i,z) (j,w)
  have he (U : Matrix.unitaryGroup I ℂ) : orbitRef X U (i,z) (j,w) = orbit L U i j := by
    simp [L,orbitRef,orbit,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      ite_mul,apply_ite]
  rw [Yoshida.entry_integral (orbitRef_integrable _)]
  simp_rw [he]
  rw [← Yoshida.entry_integral (orbit_integrable _),first_twirl]
  simp [L,partialTraceA,Matrix.trace,mul_comm]

end QuantumSwitch.Accuracy.Cut
