import QuantumSwitch.Channels.InverseRoot
import QuantumSwitch.Young.Bell.Action
import QIT.Core.Measurement

/-!
# The completed Bell square-root measurement

The complement of the support is shared uniformly over the n possible
ports. The support projection is proved to act identically on each Bell
insertion, so this completion cannot change the later fidelity trace.
-/

namespace QuantumSwitch.Port

open QIT Matrix Young.Bell
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def inverse : CMatrix (T × Words n T) := psdInvSqrt (Γ T n) (Γ_nonneg n).isHermitian

def kernel : CMatrix (T × Words n T) := 1 - inverse T n * Γ T n * inverse T n

theorem inverse_adjoint : (inverse T n)ᴴ = inverse T n :=
  psdInvSqrt_isHermitian _ _

theorem kernel_nonneg : (kernel T n).PosSemidef :=
  nonneg_iff_posSemidef.mp (sub_nonneg.mpr (psdInvSqrt_support_le_one (Γ_nonneg n)))

theorem kernel_mul : kernel T n * Γ T n = 0 := by
  rw [kernel, Matrix.sub_mul, Matrix.one_mul, inverse, InverseRoot.support_mul (Γ_nonneg n),
    sub_self]

variable {T n}

theorem kernel_insert (r : Fin n) : kernel T n * J T r = 0 := by
  let V := kernel T n
  have he : (∑ s : Fin n, (V * J T s) * (V * J T s)ᴴ) = 0 := by
    have h : V * Γ T n * Vᴴ = 0 := by rw [show V * Γ T n = 0 from kernel_mul T n, zero_mul]
    rw [Γ, Matrix.mul_sum, Matrix.sum_mul] at h
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  have hp (s : Fin n) : 0 ≤ (V * J T s) * (V * J T s)ᴴ :=
    (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  exact le_antisymm ((Finset.single_le_sum (fun s _ => hp s) (Finset.mem_univ r)).trans_eq he)
    (hp r)

theorem inverse_commute {B : CMatrix (T × Words n T)} (h : Commute (Γ T n) B) :
    Commute (inverse T n) B :=
  InverseRoot.commute _ B h

theorem kernel_commute {B : CMatrix (T × Words n T)} (h : Commute (Γ T n) B) :
    Commute (kernel T n) B :=
  (Commute.one_left B).sub_left (((inverse_commute h).mul_left h).mul_left (inverse_commute h))

variable (T n)

def effect (r : Fin n) : CMatrix (T × Words n T) :=
  inverse T n * (J T r * (J T r)ᴴ) * inverse T n + (n : ℂ)⁻¹ • kernel T n

theorem effect_nonneg (r : Fin n) : (effect T n r).PosSemidef := by
  unfold effect
  apply Matrix.PosSemidef.add
  · simpa only [inverse_adjoint] using
      (Matrix.posSemidef_self_mul_conjTranspose (J T r)).mul_mul_conjTranspose_same (inverse T n)
  · exact (kernel_nonneg T n).smul (by positivity : (0 : ℂ) ≤ (n : ℂ)⁻¹)

theorem effects_sum (hn : 0 < n) : ∑ r, effect T n r = 1 := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [effect, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, mul_inv_cancel₀ hc, one_smul, kernel, Γ, add_sub_cancel]

def measurement (hn : 0 < n) : POVM (Fin n) (T × Words n T) where
  effects := effect T n
  pos := effect_nonneg T n
  sum_eq_one := effects_sum T n hn

end

end QuantumSwitch.Port
