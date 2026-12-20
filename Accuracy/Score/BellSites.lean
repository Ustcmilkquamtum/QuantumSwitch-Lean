import Accuracy.Score.Powers
import QuantumSwitch.Young.Bell.Isometry

/-!
# Single-site Bell transfer, including all record metrics

The unnormalized sum of matrix-unit insertions is k times the normalized
Bell projector. For M D = D M = 1, multiplying on the right by Dᵀ on
the reference and M on all sites cancels the metric on the chosen site.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [DecidableEq I] {m : ℕ}

abbrev unit (i j : I) : CMatrix I := Matrix.single i j 1

def port [Fintype I] (M : CMatrix I) (t : Fin m) : CMatrix (I × Words m I) :=
  ∑ i, ∑ j, unit i j ⊗ₖ site M (unit i j) t

variable [Fintype I]

theorem port_entry (M : CMatrix I) (t : Fin m) (x y : I × Words m I) :
    port M t x y = if x.1 = x.2 t ∧ y.1 = y.2 t then
      ∏ u ∈ Finset.univ.erase t, M (x.2 u) (y.2 u) else 0 := by
  simp only [port, Matrix.sum_apply, Matrix.kroneckerMap_apply, site_entry, unit,
    Matrix.single_apply, ite_mul, one_mul, zero_mul, ite_and]
  simp [Finset.sum_ite_eq']

omit [Fintype I] in
theorem rest_product (t : Fin m) (x y : Words m I) :
    (∏ u ∈ Finset.univ.erase t, (1 : CMatrix I) (x u) (y u)) =
      if restrict I t x = restrict I t y then 1 else 0 := by
  classical
  have h : (∀ i ∈ Finset.univ.erase t, x i = y i) ↔ restrict I t x = restrict I t y := by
    constructor
    · exact fun h => funext fun i => h i (Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
    · exact fun h i hi => congrFun h ⟨i,(Finset.mem_erase.mp hi).1⟩
  simp only [Matrix.one_apply, Finset.prod_boole, h]

theorem port_one (t : Fin m) [Nonempty I] :
    port (1 : CMatrix I) t = (Fintype.card I : ℂ) • (J I t * (J I t)ᴴ) := by
  have hs : (Fintype.card I : ℂ) *
      (((Real.sqrt (Fintype.card I) : ℂ)⁻¹) * ((Real.sqrt (Fintype.card I) : ℂ)⁻¹)) = 1 := by
    have h : (Real.sqrt (Fintype.card I) : ℂ)^2 = Fintype.card I := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    rw [← mul_inv, ← sq, h, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  ext x y
  rw [port_entry, rest_product, Matrix.smul_apply, Matrix.mul_apply]
  by_cases h : x.1 = x.2 t
  · by_cases h' : y.1 = y.2 t
    · simp [Matrix.conjTranspose_apply, h, h', ite_mul, mul_ite, apply_ite (starRingEnd ℂ),
        hs,eq_comm]
    · simp [Matrix.conjTranspose_apply, h']
  · simp [Matrix.conjTranspose_apply, h]

theorem unit_mul (i j : I) (M : CMatrix I) (x y : I) :
    (unit i j * M) x y = if x = i then M j y else 0 := by
  simp [unit, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, Finset.sum_ite_irrel, eq_comm]

theorem port_transfer (D M : CMatrix I) (h : D*M = 1) (t : Fin m) :
    port (1 : CMatrix I) t * (Dᵀ ⊗ₖ power m M) = port M t := by
  unfold port
  rw [Matrix.sum_mul]
  simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, site_power, Matrix.one_mul]
  ext x y
  change _ = port M t x y
  rw [port_entry]
  have he : ∑ j, D y.1 j * M j (y.2 t) = (1 : CMatrix I) y.1 (y.2 t) := by
    rw [← Matrix.mul_apply, h]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, site_entry,
    unit_mul, Matrix.transpose_apply, ite_mul, mul_ite, zero_mul,
    mul_zero, ← mul_assoc, ← Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [he, Matrix.one_apply, ite_and]

def metric (D M : CMatrix I) (m : ℕ) := Dᵀ ⊗ₖ power m M

def bellInsert (M : CMatrix I) (m : ℕ) : CMatrix (I × Words m I) :=
  ∑ i, ∑ j, unit i j ⊗ₖ (∑ t : Fin m, site M (unit i j) t)

theorem kron_sum {A B J : Type} (M : CMatrix A) (f : J → CMatrix B) (s : Finset J) :
    M ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, M ⊗ₖ f i := by
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem bellInsert_ports (M : CMatrix I) (m : ℕ) :
    bellInsert M m = ∑ t : Fin m, port M t := by
  unfold bellInsert port
  simp only [kron_sum]
  rw [Finset.sum_comm (f := fun t i => ∑ j, unit i j ⊗ₖ site M (unit i j) t)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem bell_transfer [Nonempty I] (D M : CMatrix I) (h : D*M = 1) (m : ℕ) :
    bellInsert M m = (Fintype.card I : ℂ) • (Γ I m * metric D M m) := by
  rw [bellInsert_ports, Γ, Matrix.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← port_transfer D M h t, port_one, Matrix.smul_mul]
  rfl

end QuantumSwitch.Accuracy.Score
