import Accuracy.Optimal.Shared.BPrice.Stage
import Accuracy.Optimal.Precision.PairPrice

/-! # The bright derivative stores its target column orthogonally -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Defect
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open BPrice

variable (F : Frames k K) (c e : Bit) (x y z w : Fin k)

def light (x z : Fin k) : ℂ := if x = z then 2⁻¹ else 0

theorem rise_cross :
    pull (rise F c e (x,y)) (rise F c e (z,w)) =
      light x z • BPrice.inject K 1 e (columnUnit (y,w)) := by
  ext ⟨a,r,g,u⟩ ⟨b,t,h,v⟩
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,rise,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_add,Fintype.sum_unique,Matrix.of_apply,BPrice.inject,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,smul_eq_mul]
  by_cases hu : r = 1 ∧ (g,u) = (e,y)
  · obtain ⟨hr,hh⟩ := hu
    obtain ⟨hg,hx⟩ := Prod.mk.inj hh
    subst r; subst g; subst u
    by_cases hv : t = 1 ∧ (h,v) = (e,w)
    · obtain ⟨ht,hh⟩ := hv
      obtain ⟨hg,hx⟩ := Prod.mk.inj hh
      subst t; subst h; subst v
      simp only [and_self,ite_true,axis_bell_pair]
      by_cases ha : a = b <;> by_cases hz : x = z <;>
        simp [ha,hz,light,Precision.boost,atGroup,columnUnit,unitEntry]
    simp only [ite_eq_right hv,mul_zero,Finset.sum_const_zero]
    simp [Precision.boost,atGroup,columnUnit,unitEntry]
    grind
  simp only [ite_eq_right hu,map_zero,zero_mul,Finset.sum_const_zero]
  simp [Precision.boost,atGroup,columnUnit,unitEntry]
  grind

variable [NeZero k] [NeZero K]

theorem install_mixed (A D : Precision.Active k K) :
    mixed (install A 1) (install D 1) = resetLaw (pull A D) := by
  change innerStep (T := Device k K) (install A 1) _ = _
  rw [install_pull,Matrix.conjTranspose_one]
  simp only [Matrix.one_mul,Matrix.mul_one]
  rfl

theorem light_mixed :
    mixed (World.dB (World.U K) F c e (x,y)) (World.dB (World.U K) F c e (z,w)) =
      light x z • resetLaw (BPrice.inject K 1 e (columnUnit (y,w))) := by
  change mixed (install (rise F c e (x,y)) 1) (install (rise F c e (z,w)) 1) = _
  rw [install_mixed,rise_cross,map_smul]

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
