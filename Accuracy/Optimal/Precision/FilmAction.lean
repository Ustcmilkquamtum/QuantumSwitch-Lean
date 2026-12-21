import Accuracy.Optimal.Precision.Film

/-!
# Static and frame-dependent actions on the output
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

namespace Film

variable {X Y Z : Type} [Fintype X]

def apply (M : World k K → Matrix Y X ℂ)
    (h : ∀ i j, Continuous (fun w => M w i j)) : Film k K X →ₗ[ℂ] Film k K Y where
  toFun x := ⟨fun w => M w *ᵥ x w,continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => (h i j).mul (x.coord j)⟩
  map_add' x y := by
    apply ContinuousMap.ext
    intro w
    exact Matrix.mulVec_add _ _ _
  map_smul' a x := by
    apply ContinuousMap.ext
    intro w
    exact Matrix.mulVec_smul (M w) a (x w)

def act (M : Matrix Y X ℂ) : Film k K X →ₗ[ℂ] Film k K Y :=
  apply (fun _ => M) (fun _ _ => continuous_const)

@[simp] theorem apply_at (M : World k K → Matrix Y X ℂ)
    (h : ∀ i j, Continuous (fun w => M w i j)) (x : Film k K X) (w : World k K) :
    apply M h x w = M w *ᵥ x w := rfl

@[simp] theorem act_at (M : Matrix Y X ℂ) (x : Film k K X) (w : World k K) :
    act M x w = M *ᵥ x w := rfl

theorem act_add (M N : Matrix Y X ℂ) (x : Film k K X) :
    act (M + N) x = act M x + act N x := by
  apply ContinuousMap.ext
  intro w
  exact Matrix.add_mulVec _ _ _

theorem act_neg (M : Matrix Y X ℂ) (x : Film k K X) :
    act (-M) x = -act M x := by
  apply ContinuousMap.ext
  intro w
  exact Matrix.neg_mulVec _ _

theorem act_scale (a : ℂ) (M : Matrix Y X ℂ) (x : Film k K X) :
    act (a • M) x = a • act M x := by
  apply ContinuousMap.ext
  intro w
  exact Matrix.smul_mulVec _ _ _

theorem act_sum {I : Type} (s : Finset I) (A : I → Matrix Y X ℂ)
    (x : Film k K X) : act (∑ i ∈ s, A i) x = ∑ i ∈ s, act (A i) x := by
  apply ContinuousMap.ext
  intro w
  simp only [act_at,ContinuousMap.sum_apply,Matrix.sum_mulVec]

theorem compose [Fintype Y] (M : Matrix Z Y ℂ) (N : Matrix Y X ℂ) (x : Film k K X) :
    act M (act N x) = act (M * N) x := by
  apply ContinuousMap.ext
  intro w
  exact Matrix.mulVec_mulVec _ _ _

variable [NeZero k] [Fintype Y]

theorem duet_act (M : Matrix Y X ℂ) (x : Film k K Y) (y : Film k K X) :
    x.duet (act M y) = (act Mᴴ x).duet y := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => adjoint_pair M _ _)

theorem act_mass {M : Matrix Y X ℂ} {a : ℝ} (h : Bound a M) (x : Film k K X) :
    (act M x).mass ≤ a * x.mass := by
  rw [mass,mass,← integral_const_mul]
  exact integral_mono (act M x).integrable_weight (x.integrable_weight.const_mul a)
    fun w => h (x w)

theorem mass_add (x y : Film k K X) :
    (x+y).mass ≤ 2 * (x.mass + y.mass) := by
  have h := x.integrable_weight.add y.integrable_weight
  rw [mass,mass,mass,← integral_add x.integrable_weight y.integrable_weight,← integral_const_mul]
  exact integral_mono (x+y).integrable_weight (h.const_mul 2)
    fun w => weight_add_le (x w) (y w)

theorem mass_scale (a : ℂ) (x : Film k K X) :
    (a • x).mass = ‖a‖^2 * x.mass := by
  simp only [mass,ContinuousMap.smul_apply,weight_scale,integral_const_mul]

theorem mass_le {a : ℝ} {x : Film k K X} (h : ∀ w, weight (x w) ≤ a) : x.mass ≤ a := by
  exact (integral_mono x.integrable_weight (integrable_const a) h).trans_eq
    (by simp)

end Film

end QuantumSwitch.Accuracy.Optimal.Precision
