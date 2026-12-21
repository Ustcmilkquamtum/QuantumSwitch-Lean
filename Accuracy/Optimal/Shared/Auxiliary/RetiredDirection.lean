import Accuracy.Optimal.Shared.RouteBound
import Accuracy.Optimal.Shared.Rank
import Accuracy.Optimal.Shared.ValueBound
import Accuracy.Optimal.Shared.RowTail
import QuantumSwitch.Circuits.Basic

/-!
# Unit vectors in the active space

The common ambient quadrature may include a direction killed by the
active projection. Its Kraus matrix vanishes. Every other retirement is
reported as the unit vector along the projected direction.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T} {n R : ℕ}

def unitize (v : T → ℂ) : T → ℂ := (((Real.sqrt (lengthSq v))⁻¹ : ℝ) : ℂ) • v

omit [DecidableEq T] in
theorem unitize_length {v : T → ℂ} (hv : v ≠ 0) : lengthSq (unitize v) = 1 := by
  have hp := lt_of_le_of_ne (lengthSq_nonneg v) (Ne.symm (mt (lengthSq_eq_zero v).mp hv))
  rw [unitize,lengthSq_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,
    Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

omit [DecidableEq T] in
theorem unitize_axis (v : T → ℂ) : ray (unitize v) = axis v := by
  ext i j
  simp only [ray,unitize,axis,Matrix.vecMulVec_apply,Pi.smul_apply,Pi.star_apply,
    star_mul',Complex.star_def,Complex.conj_ofReal,Matrix.smul_apply,Complex.real_smul,
    smul_eq_mul]
  have he : (((Real.sqrt (lengthSq v))⁻¹ : ℝ) : ℂ)^2 = ((lengthSq v)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (lengthSq_nonneg _)]
  rw [← he]
  ring

omit [DecidableEq T] in
theorem unitize_active (hq : IsStarProjection Q) (v : T → ℂ) :
    Q *ᵥ unitize (Q *ᵥ v) = unitize (Q *ᵥ v) := by
  rw [unitize,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hq.isIdempotentElem.eq]

omit [DecidableEq T] in
theorem unitize_removed (hq : IsStarProjection Q) (v : T → ℂ) :
    shrink Q v *ᵥ unitize (Q *ᵥ v) = 0 := by
  have ha (x : T → ℂ) : axis x *ᵥ x = x := by
    by_cases hx : lengthSq x = 0
    · rw [(lengthSq_eq_zero _).mp hx,Matrix.mulVec_zero]
    rw [axis,Matrix.smul_mulVec,ray_apply,← lengthSq_inner,Complex.coe_smul,inv_smul_smul₀ hx]
  rw [shrink,Matrix.sub_mulVec,unitize_active hq,unitize,Matrix.mulVec_smul,ha,sub_self]

theorem unitize_loss {η : ℝ} (ha : 0 ≤ η) (hq : IsStarProjection Q) (w : T → ℂ)
    {v : T → ℂ} (hv : lengthSq v ≤ 1) (he : Q *ᵥ v ≠ 0) :
    lossFactor R η w (unitize (Q *ᵥ v)) ≤ lossFactor R η (Q *ᵥ w) v := by
  have hp := lt_of_le_of_ne (lengthSq_nonneg _) (Ne.symm (mt (lengthSq_eq_zero _).mp he))
  have hh : 1 ≤ (lengthSq (Q *ᵥ v))⁻¹ := (one_le_inv₀ hp).mpr ((projection_le hq v).trans hv)
  rw [lossFactor,lossFactor,Real.exp_le_exp,unitize,dotProduct_smul,smul_eq_mul,norm_mul,
    mul_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hp.le,
    star_mulVec,← dotProduct_mulVec,show Qᴴ = Q from hq.isSelfAdjoint]
  exact mul_le_mul_of_nonpos_left (le_mul_of_one_le_left (sq_nonneg _) hh)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem retire_nonzero [Nonempty T] (F : SphereRule T (n+1) (3*R))
    (hq : IsStarProjection Q) (hr : 0 < R)
    {s : {s : Finset (Fin (n+1)) // s.card = R}} {j : Fin F.size}
    (h : F.process Q (some (s,j)) ≠ 0) : Q *ᵥ F.sample j ≠ 0 := by
  intro hv
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (s.property.symm ▸ hr : 0 < s.val.card)
  have hz : removeRow s.val (0 : T → ℂ) = 0 := by
    ext r x
    simp [removeRow,Finset.prod_eq_zero hi]
  have ht := enqueue_active n R hq
  apply h
  change F.kraus s.val j * enqueue n R Q = 0
  rw [SphereRule.kraus,SphereRule.rowMap,
    ← ht,← Matrix.mul_assoc,Matrix.mul_assoc _ (retireRoot _ _ _),
    (retireRoot_tensor hr (n+1) Q).eq,← Matrix.mul_assoc _ (wordPower _ Q),
    Matrix.smul_mul,removeRow_tensor,show Qᴴ = Q from hq.isSelfAdjoint,hv,hz]
  simp

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
