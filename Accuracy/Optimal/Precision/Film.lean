import Accuracy.Optimal.Precision.CombMotion

/-!
# Squared norms and pairings over all public frames
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open MeasureTheory

abbrev Film (k K : ℕ) (X : Type) := C(World k K, X → ℂ)

namespace Film

variable {X Y : Type} [Fintype X] [Fintype Y] [NeZero k]
  (x y z : Film k K X)

omit [Fintype X] [NeZero k] in
theorem coord (i : X) : Continuous (fun w => x w i) :=
  (continuous_apply i).comp x.continuous

def duet : ℂ := ∫ w, overlap (x w) (y w) ∂World.law k K
def mass : ℝ := ∫ w, weight (x w) ∂World.law k K

omit [NeZero k] in
theorem continuous_overlap : Continuous (fun w => overlap (x w) (y w)) :=
  continuous_finsetSum _ fun i _ => (x.coord i).star.mul (y.coord i)

omit [NeZero k] in
theorem continuous_weight : Continuous (fun w => weight (x w)) :=
  continuous_finsetSum _ fun i _ => (x.coord i).norm.pow _

theorem integrable_pair : Integrable (fun w => overlap (x w) (y w)) (World.law k K) :=
  (x.continuous_overlap y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_weight : Integrable (fun w => weight (x w)) (World.law k K) :=
  x.continuous_weight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_nonneg : 0 ≤ x.mass := integral_nonneg fun _ => weight_nonneg _

theorem duet_self : x.duet x = x.mass := by
  simp only [duet,mass,overlap_self,integral_complex_ofReal]

theorem duet_flip : y.duet x = conj (x.duet y) := by
  simp only [duet,← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => overlap_flip _ _)

theorem duet_add_left : (x+y).duet z = x.duet z + y.duet z := by
  simp only [duet,ContinuousMap.add_apply,overlap_add_left]
  exact integral_add (x.integrable_pair z) (y.integrable_pair z)

theorem duet_add_right : x.duet (y+z) = x.duet y + x.duet z := by
  rw [duet_flip,duet_add_left,map_add,← duet_flip,← duet_flip]

theorem duet_sub_left : (x-y).duet z = x.duet z - y.duet z := by
  simp only [duet,ContinuousMap.sub_apply,overlap_sub_left]
  exact integral_sub (x.integrable_pair z) (y.integrable_pair z)

theorem duet_sub_right : x.duet (y-z) = x.duet y - x.duet z := by
  rw [duet_flip,duet_sub_left,map_sub,← duet_flip,← duet_flip]

theorem duet_smul_left (a : ℂ) : (a • x).duet y = conj a * x.duet y := by
  simp only [duet,ContinuousMap.smul_apply,overlap_smul_left,integral_const_mul]

theorem duet_smul_right (a : ℂ) : x.duet (a • y) = a * x.duet y := by
  rw [duet_flip,duet_smul_left,map_mul,starRingEnd_self_apply,← duet_flip]

theorem duet_sum_left {I : Type} (s : Finset I) (u : I → Film k K X) :
    (∑ i ∈ s, u i).duet y = ∑ i ∈ s, (u i).duet y := by
  simp only [duet,ContinuousMap.sum_apply,overlap_sum_left]
  exact integral_finsetSum _ (fun i _ => (u i).integrable_pair y)

theorem duet_sum_right {I : Type} (s : Finset I) (u : I → Film k K X) :
    y.duet (∑ i ∈ s, u i) = ∑ i ∈ s, y.duet (u i) := by
  rw [duet_flip,duet_sum_left,map_sum]
  exact Finset.sum_congr rfl (fun i _ => (duet_flip _ _).symm)

theorem duet_sq : ‖x.duet y‖^2 ≤ x.mass * y.mass := by
  let : PreInnerProductSpace.Core ℂ (Film k K X) := {
    inner := duet
    conj_inner_symm := fun u v => (duet_flip v u).symm
    re_inner_nonneg := fun u => by
      change 0 ≤ (duet u u).re
      rw [duet_self,Complex.ofReal_re]
      exact u.mass_nonneg
    add_left := duet_add_left
    smul_left := duet_smul_left }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  change ‖duet x y‖ * ‖duet y x‖ ≤ (duet x x).re * (duet y y).re at h
  rwa [duet_flip x y,RCLike.norm_conj,duet_self,duet_self,Complex.ofReal_re,Complex.ofReal_re,
    ← sq] at h

end Film

end QuantumSwitch.Accuracy.Optimal.Precision
