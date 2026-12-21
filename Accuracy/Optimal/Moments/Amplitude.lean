import Accuracy.Optimal.Moments.Outside
import Accuracy.Optimal.Moments.Steering

/-! # The source is conjugate-linear before the directional choice -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Lower Lower.Frame
open scoped Kronecker ComplexConjugate

variable {k q : ℕ} {P : Chain k q} (c e : Bit) (x : Fin k) (v : Fin k → ℂ)

def fixedTarget (hv : weight v = 1) : Axes k where
  dir b := if b = c then Pi.single x 1 else v
  unit b := by
    by_cases h : b = c
    · simp [h,weight,Pi.single_apply,apply_ite norm]
    simp [h,hv]

theorem fixedTarget_unit (hv : weight v = 1) (h : c ≠ e) (i j : Fin k) :
    (fixedTarget c x v hv).unitOp (c,i) (e,j) = mark c e x v i j := by
  ext r s
  rw [Axes.unitOp_entry]
  rcases r with _|⟨a,t,l⟩
  · simp [mark,Matrix.sum_apply]
  rcases s with _|⟨b,u,m⟩
  · simp [mark,Matrix.sum_apply]
  have ht : (fixedTarget c x v hv).dir c t = if t = x then 1 else 0 := by
    simp [fixedTarget,Pi.single_apply]
  have hu : (fixedTarget c x v hv).dir e u = v u := by simp [fixedTarget,Ne.symm h]
  by_cases ha : a = c
  · subst a
    by_cases hb : b = e
    · subst b
      simp [mark,Matrix.sum_apply,Matrix.single_apply,ht,hu,ite_and,
        apply_ite (starRingEnd ℂ),mul_ite,ite_mul,Finset.sum_ite_irrel]
      split_ifs <;> first | rfl | grind
    · simp [mark,Matrix.sum_apply,hb,Ne.symm hb]
  · simp [mark,Matrix.sum_apply,ha,Ne.symm ha]

theorem mark_add (w : Fin k → ℂ) (i j : Fin k) :
    mark c e x (v+w) i j = mark c e x v i j + mark c e x w i j := by
  simp only [mark,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

theorem mark_scale (a : ℂ) (i j : Fin k) :
    mark c e x (a • v) i j = conj a • mark c e x v i j := by
  simp only [mark,Pi.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]

namespace Chain.Choice
variable (K : P.Choice) (z : K.outcomes)

def amp (c e : Bit) (x : Fin k) (V : Basis k) (v : Fin k → ℂ) :
    (Fin k × Fin k) × Tape k q × K.dest z → ℂ :=
  fun y => K.measure z (P.block c e x v y.1.1 y.1.2 V) y.2

theorem amp_anti (V : Basis k) : Anti (K.amp z c e x V) := by
  have hh (u : Fin k → ℂ) (i j : Fin k) :
      totalMark q P.Last c e x u i j = letters q P.Last (mark c e x u i j) := rfl
  constructor
  · intro u w
    funext y
    simp only [amp,block,hh,mark_add,map_add,Matrix.add_mulVec,measure,Matrix.mulVec_add,
      Pi.add_apply]
  intro a u
  funext y
  simp only [amp,block,hh,mark_scale,map_smul,Matrix.smul_mulVec,measure,Matrix.mulVec_smul,
    Pi.smul_apply]

theorem amp_eq (V : Basis k) (hv : weight v = 1) (h : c ≠ e) :
    K.amp z c e x V v =
      Column.column ((fixedTarget c x v hv).transfer q (K.dest z) c e)
        (K.measure z (P.run V)) := by
  funext y
  rw [Column.column,measure_transfer,Axes.transfer,fixedTarget_unit _ _ _ _ _ h]
  rfl

theorem amp_weight (V : Basis k) (hv : weight v = 1) (h : c ≠ e) :
    weight (K.amp z c e x V v) =
      Column.mass ((fixedTarget c x v hv).transfer q (K.dest z) c e) 1
        (K.measure z (P.run V)) := by
  rw [amp_eq _ _ _ _ _ _ _ hv h,Column.weight_column]

end Chain.Choice
end QuantumSwitch.Accuracy.Optimal.Moments
