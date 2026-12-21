import Accuracy.Optimal.Shared.Damping
import Accuracy.Optimal.Shared.Quadrature

/-!
# A single finite set of directions valid for every tilt

For an R-site removal, the angular penalty is majorized by a power of
a polynomial of bidegree (1,1). This permits a finite list of outcomes
chosen independently of the direction to be tested later.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Haar Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def angularPenalty (r : ℕ) (η : ℝ) (w v : T → ℂ) : ℝ :=
  (1 - η * ‖star w ⬝ᵥ v‖^2)^r

def rayEntry (v : T → ℂ) : Option (T × T) → ℂ
  | none => 1
  | some (i,j) => ray v i j

def directionCoeff (η : ℝ) (w : T → ℂ) : Option (T × T) → ℂ
  | none => 1
  | some (i,j) => -(η : ℂ) * star (w i) * w j

omit [DecidableEq T] in
theorem angular_linear (η : ℝ) (w v : T → ℂ) :
    ((1 - η * ‖star w ⬝ᵥ v‖^2 : ℝ) : ℂ) =
      ∑ j, directionCoeff η w j * rayEntry v j := by
  have he : ‖star v ⬝ᵥ w‖ = ‖star w ⬝ᵥ v‖ := by
    rw [← norm_star (star v ⬝ᵥ w),star_dotProduct,star_star,dotProduct_comm]
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,← he,← ray_form,
    Fintype.sum_option,Fintype.sum_prod_type]
  simp only [directionCoeff,rayEntry,mul_one,mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq T] in
theorem angular_power (r : ℕ) (η : ℝ) (w v : T → ℂ) :
    (angularPenalty r η w v : ℂ) =
      ∑ d : Words r (Option (T × T)), (∏ i, directionCoeff η w (d i)) * ∏ i, rayEntry v (d i) := by
  rw [angularPenalty,Complex.ofReal_pow,angular_linear]
  have he := Fintype.prod_sum (fun _ : Fin r =>
    fun j => directionCoeff η w j * rayEntry v j)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  rw [he]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

abbrev RayTests (T : Type) (n r : ℕ) :=
  Finset (Fin n) × Words n T × Words n T × Words r (Option (T × T))

def rayTest {r : ℕ} (a : RayTests T n r) (v : T → ℂ) : ℂ :=
  (∏ i, rayEntry v (a.2.2.2 i)) * masked a.1 (ray v) a.2.1 a.2.2.1

theorem rayTest_continuous (i : T) {r : ℕ} (a : RayTests T n r) :
    Continuous (fun U => rayTest a (direction i U)) := by
  have hv (j : Option (T × T)) : Continuous (fun U => rayEntry (direction i U) j) := by
    cases j with
    | none => exact continuous_const
    | some p => simp only [rayEntry,ray,vecMulVec]; fun_prop
  unfold rayTest
  apply Continuous.mul (continuous_finsetProd _ fun j _ => hv _)
  simp only [masked_ray_entry]
  fun_prop

theorem penalty_test (s : Finset (Fin n)) (r : ℕ) (η : ℝ) (w v : T → ℂ)
    (u y : Words n T) :
    angularPenalty r η w v • masked s (ray v) u y =
      ∑ d : Words r (Option (T × T)), (∏ i, directionCoeff η w (d i)) *
        rayTest (s,u,y,d) v := by
  rw [Complex.real_smul,angular_power,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

structure SphereRule (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n r : ℕ) where
  size : ℕ
  anchor : T
  weight : Fin size → ℝ
  sample : Fin size → T → ℂ
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j, weight j = 1
  unit : ∀ j, lengthSq (sample j) = 1
  exact_test : ∀ a : RayTests T n r,
    ∑ j, weight j • rayTest a (sample j) =
      ∫ U, rayTest a (direction anchor U) ∂unitaryHaarMeasure

variable [Nonempty T]

theorem sphereRule_exists (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n r : ℕ) :
    Nonempty (SphereRule T n r) := by
  let i := Classical.arbitrary T
  obtain ⟨ι,inst,w,p,hp,hw,he⟩ := finite_quadrature_family unitaryHaarMeasure
      (f := fun a : RayTests T n r => fun U => rayTest a (direction i U))
      (rayTest_continuous i)
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι,i,w ∘ e,fun j => direction i (p (e j)),fun j => hp (e j),
    (Equiv.sum_comp e w).trans hw,fun _ => direction_unit _ _,?_⟩⟩
  intro a
  exact (Equiv.sum_comp e (fun j => w j • rayTest a (direction i (p j)))).trans (he a)

theorem SphereRule.penalty {r : ℕ} (F : SphereRule T n r)
    (s : Finset (Fin n)) (η : ℝ) (w : T → ℂ) :
    (∑ j, F.weight j • (angularPenalty r η w (F.sample j) • masked s (ray (F.sample j)))) =
      meanMat unitaryHaarMeasure (fun U =>
        angularPenalty r η w (direction F.anchor U) • masked s (ray (direction F.anchor U))) := by
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,meanMat_apply]
  simp_rw [penalty_test,Finset.smul_sum]
  rw [Finset.sum_comm]
  have hi (d : Words r (Option (T × T))) := ((rayTest_continuous F.anchor (s,u,v,d)).integrable_of_hasCompactSupport
    (μ := unitaryHaarMeasure) (HasCompactSupport.of_compactSpace _)).const_mul
      (∏ i, directionCoeff η w (d i))
  rw [integral_finsetSum _ fun d _ => hi d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul,← F.exact_test]
  simp only [Finset.mul_sum,Complex.real_smul,mul_left_comm]

theorem SphereRule.mean {r : ℕ} (F : SphereRule T n r) (s : Finset (Fin n)) :
    (∑ j, F.weight j • masked s (ray (F.sample j))) =
      meanMat unitaryHaarMeasure (fun U => masked s (ray (direction F.anchor U))) := by
  simpa [angularPenalty] using F.penalty s 0 0

theorem SphereRule.complete {r : ℕ} (F : SphereRule T n r) (s : Finset (Fin n)) :
    symDimension (Fintype.card T) s.card •
      (∑ j, F.weight j • masked s (ray (F.sample j))) =
        subsetSym (Young.wires T n) s := by
  rw [F.mean,masked_direction_mean]

end QuantumSwitch.Accuracy.Optimal.Shared
