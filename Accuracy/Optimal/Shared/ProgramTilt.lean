import Accuracy.Optimal.Shared.ProgramRow

/-! # Scalar tilts of one coherent group -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Lower Lower.Frame Moments Moments.Layers

variable {k : ℕ}

theorem diagBlock_inc (g : Bit) (Z : CMatrix (Data k)) :
    diagBlock Z g = (inc k g)ᴴ * Z * inc k g := by
  ext i j
  simp [diagBlock,inc,Matrix.mul_apply,mul_ite,ite_mul]

theorem group_form (g : Bit) (Z : CMatrix (Data k)) (w : Fin k → ℂ) :
    realForm Z (inc k g *ᵥ w) = realForm (diagBlock Z g) w := by
  rw [realForm,realForm,diagBlock_inc,star_mulVec,← dotProduct_mulVec,
    mulVec_mulVec,mulVec_mulVec]

theorem group_tilt (g : Bit) (w : Fin k → ℂ) (τ : ℝ)
    (x : Data k × Data k → ℂ) :
    tiltScore (damp (inc k g *ᵥ w) τ) x = τ * realForm (diagBlock (collectiveK x) g) w := by
  rw [tiltScore,damp,sub_sub_cancel,Matrix.smul_mul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,trace_mul_comm,mul_ray_trace,group_form]

def groupShift (g : Bit) (w : Fin k → ℂ) (τ : ℝ) : CMatrix (Data k) :=
  invRoot (damp (inc k g *ᵥ w) τ)

def groupPenalty (R : ℕ) (η : ℝ) (D : CMatrix (Fin k)) (w : Fin k → ℂ) : ℝ :=
  Real.exp (-(4 * η * R * realForm D w))

def groupScore (R : ℕ) (τ η : ℝ) (g : Bit) (w : Fin k → ℂ)
    (D : CMatrix (Fin k)) (x : Data k × Data k → ℂ) : ℝ :=
  Real.exp (τ * realForm (diagBlock (collectiveK x) g) w - 4 * η * R * realForm D w)

variable {τ : ℝ} {L : Layers} {X : Type} [Fintype X]

theorem measured_group (M : Matrix (L.Space (Data k)) X ℂ)
    (R : ℕ) (hta : 0 ≤ τ) (htb : τ ≤ 1/4) (η : ℝ) (g : Bit) {w : Fin k → ℂ}
    (hw : lengthSq w = 1) (D : CMatrix (Fin k)) :
    Integrable (fun x => groupScore R τ η g w D x * L.measuredMass M x)
      (standard (Data k × Data k)) ∧
    (∫ x, groupScore R τ η g w D x * L.measuredMass M x ∂standard (Data k × Data k)) =
      ((1-τ)⁻¹)^(2*k) * (groupPenalty R η D w *
        hsMass (L.action (groupShift g w τ) * M)) := by
  have hv : lengthSq (inc k g *ᵥ w) = 1 := (lengthSq_iso _ (inc_gram g k) w).trans hw
  have hp := damp_posDef hv.le hta (by linarith)
  have hm := L.measuredMass_tilt hp M
  have he (x : Data k × Data k → ℂ) :
      groupScore R τ η g w D x * L.measuredMass M x =
        groupPenalty R η D w *
          (Real.exp (tiltScore (damp (inc k g *ᵥ w) τ) x) * L.measuredMass M x) := by
    rw [groupScore,groupPenalty,group_tilt,← mul_assoc,← Real.exp_add,sub_eq_add_neg,
      add_comm _ (-(4 * η * R * realForm D w))]
  simp_rw [he]
  refine ⟨hm.1.const_mul _,?_⟩
  rw [integral_const_mul,hm.2,damp_det,hv,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1-τ),groupShift,mul_left_comm]
  simp [Data,Bit]

theorem measured_scoreSum (M : Matrix (L.Space (Data k)) X ℂ)
    (F : RowRule (Fin k) (Fintype.card (Fin k)+1))
    (R : ℕ) (hta : 0 ≤ τ) (htb : τ ≤ 1/4) (η : ℝ) (D : Bit → CMatrix (Fin k)) :
    Integrable (fun x => scoreSum F R τ η (collectiveK x) D * L.measuredMass M x)
      (standard (Data k × Data k)) ∧
    (∫ x, scoreSum F R τ η (collectiveK x) D * L.measuredMass M x
      ∂standard (Data k × Data k)) =
        ∑ g, ∑ j, F.weight j * (((1-τ)⁻¹)^(2*k) * (groupPenalty R η (D g) (F.sample j) *
          hsMass (L.action (groupShift g (F.sample j) τ) * M))) := by
  let f (g : Bit) (j : Fin F.size) (x : Data k × Data k → ℂ) :=
    F.weight j * (groupScore R τ η g (F.sample j) (D g) x * L.measuredMass M x)
  have hi (g : Bit) (j : Fin F.size) : Integrable (f g j) (standard (Data k × Data k)) :=
    (measured_group M R hta htb η g (F.unit j) (D g)).1.const_mul _
  have he : (fun x => scoreSum F R τ η (collectiveK x) D * L.measuredMass M x) =
      fun x => ∑ g, ∑ j, f g j x := by
    simp only [scoreSum,Finset.sum_mul,mul_assoc,f,groupScore]
  rw [he]
  have hh (g : Bit) : Integrable (fun x => ∑ j, f g j x) (standard (Data k × Data k)) :=
    integrable_finsetSum _ fun j _ => hi g j
  refine ⟨integrable_finsetSum _ fun g _ => hh g,?_⟩
  rw [integral_finsetSum _ fun g _ => hh g]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ fun j _ => hi g j]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul,(measured_group M R hta htb η g (F.unit j) (D g)).2]

end QuantumSwitch.Accuracy.Optimal.Shared
