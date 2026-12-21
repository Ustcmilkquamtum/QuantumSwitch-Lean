import Accuracy.Optimal.Shared.Defect.Bright
import Accuracy.Optimal.Shared.BPrice.Mixture
import Accuracy.Optimal.Precision.FlashNorm

/-! # The filtered dark derivative with the Y-index kept on each side -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Defect
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open BPrice

variable (F : Frames k K) (c e : Bit) (i j r : Fin k)

def dark (i j : Fin k) := flashB F (payloadB k K) (every K) 1 c e (i,j)

theorem dark_cross (D : CMatrix (Record k)) (u v : Code k K) :
    pull (dark F c e i j) (alter D (dark F c e i r)) u v =
      conj (coeff 1) * coeff 1 *
        (∑ s, ∑ y,
          conj (flash F.T F.VB 2 (payloadB k K) (every K) 1 c e (i,j) s y u) *
            flash F.T F.VB 2 (after D (payloadB k K)) (every K) 1 c e (i,r) s y v) := by
  rw [dark,dark,alter_flashB,pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,flashB,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero,Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dark_move (X Y : CMatrix (Fin k)) :
    pull (dark F c e i j) (alter (move e e (X ⊗ₖ Y)) (dark F c e i r)) =
      ((2:ℂ)⁻¹ * (k:ℂ)⁻¹ * Y j r) • BPrice.inject K 1 e X := by
  ext ⟨a,s,g,x⟩ ⟨b,t,h,y⟩
  rw [dark_cross]
  simp only [flash,Matrix.of_apply,focus,every,true_and,atGroup,BPrice.inject,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.smul_apply,smul_eq_mul,World.boost_fixed]
  by_cases hu : (1:Bit) = s ∧ e = g
  · by_cases hv : (1:Bit) = t ∧ e = h
    · obtain ⟨hs,hg⟩ := hu
      obtain ⟨ht,hh⟩ := hv
      subst s; subst g; subst t; subst h
      simp only [and_self,ite_true,simple_columns,conj_bell,bell_sq,payload,move,
        Matrix.of_apply,xy,one_ne_zero,ite_false,Matrix.kroneckerMap_apply]
      by_cases ha : a = b
      · subst b
        simp [Precision.coeff,bell_sq,conj_bell]
        ring
      simp [Precision.axis_pair,ha]
    simp only [ite_eq_right hv,mul_zero,Finset.sum_const_zero]
    rw [ite_eq_right (by grind),mul_zero]
  simp only [ite_eq_right hu,map_zero,zero_mul,Finset.sum_const_zero,mul_zero]
  rw [ite_eq_right (by grind),mul_zero]

variable [NeZero k] [NeZero K]

theorem dark_mixed (Q X Y : CMatrix (Fin k)) :
    mixed (World.dB (World.B K) F c e (i,j))
      (screenRecord (filtered Q e X Y) (World.dB (World.B K) F c e (i,r))) =
      ((tariff k : ℂ) * (Q * Y * Q) j r) • resetLaw (BPrice.inject K 1 e X) := by
  let D := move e e (X ⊗ₖ (Q * Y * Q))
  have he : screenRecord (filtered Q e X Y) (install (dark F c e i r) 1) =
      (3:ℂ)⁻¹ • screenRecord D (install (dark F c e i r) 1) :=
    filter_apply Q X Y e _
  change mixed (install (dark F c e i j) 1)
    (screenRecord (filtered Q e X Y) (install (dark F c e i r) 1)) = _
  rw [he,map_smul,screen_install,install_mixed]
  unfold D
  rw [dark_move,map_smul,smul_smul]
  congr 1
  simp [tariff]
  ring

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
