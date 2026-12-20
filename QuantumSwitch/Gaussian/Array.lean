import QuantumSwitch.Gaussian.Chernoff
import QuantumSwitch.Gaussian.Survival
import QuantumSwitch.Gaussian.Sphere
import QuantumSwitch.Gaussian.Union

/-! # Scalar and vector tests of an independent Gaussian matrix -/

open MeasureTheory Finset Matrix Real
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type} [Fintype I] [Fintype J]

def array (x : I × J → ℂ) := Matrix.of fun i j => x (i,j)

def action [DecidableEq J] (M : Matrix I J ℂ) : Vec J →L[ℂ] Vec I :=
  M.toEuclideanLin.toContinuousLinearMap

theorem action_apply [DecidableEq J] (M : Matrix I J ℂ) (v : Vec J) :
    action M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl

theorem unit_length {v : Vec I} (hv : ‖v‖ = 1) : lengthSq v.ofLp = 1 := by
  rw [lengthSq_norm, WithLp.toLp_ofLp,hv,one_pow]

theorem star_length (v : I → ℂ) : lengthSq (star v) = lengthSq v := by
  simp [lengthSq]

theorem test_scalar [DecidableEq J] {u : Vec I} {v : Vec J} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    MeasurePreserving (fun x => ⟪u,action (array x) v⟫_ℂ) (standard (I × J)) standardOne := by
  have h := (scalar (star u.ofLp) (by rw [star_length,unit_length hu])).comp
    (rows I _ (unit_length hv))
  convert h using 1
  funext x
  rw [EuclideanSpace.inner_eq_star_dotProduct,action_apply]
  rfl

theorem test_tail [DecidableEq J] {u : Vec I} {v : Vec J} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (standard (I × J)).real {x | t < ‖⟪u,action (array x) v⟫_ℂ‖} =
      exp (-t^2) := by
  exact (pull (test_scalar hu hv) (s := {z | t < ‖z‖})
    (measurableSet_lt measurable_const measurable_norm)).trans (survival ht)

theorem test_vector {v : Vec I} (hv : ‖v‖ = 1) (J : Type) [Fintype J] :
    (standard (I × J)).real {x | ¬(3/4 * (Fintype.card J : ℝ) ≤
      lengthSq ((array x)ᴴ *ᵥ v.ofLp) ∧
      lengthSq ((array x)ᴴ *ᵥ v.ofLp) ≤ 5/4 * (Fintype.card J : ℝ))} ≤
      2 * exp (-(Fintype.card J : ℝ)/50) := by
  have h := (rows J (star v.ofLp) (by rw [star_length,unit_length hv])).comp
    (reindex (Equiv.prodComm I J))
  let f : (I × J → ℂ) → J → ℂ := fun x j => ∑ i, x (i,j) * star (v i)
  have he (x : I × J → ℂ) : lengthSq ((array x)ᴴ *ᵥ v.ofLp) = lengthSq (f x) := by
    rw [← star_length (f x)]
    congr 1
    funext j
    simp [f,array,mulVec,dotProduct]
  simp_rw [he]
  refine le_trans (le_of_eq ?_) (length_tail J)
  have hm : Measurable (lengthSq (I := J)) := by unfold lengthSq; fun_prop
  exact pull (show MeasurePreserving f _ _ from h)
    ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)).compl

end QuantumSwitch.Gaussian
