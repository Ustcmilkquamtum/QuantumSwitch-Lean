import Accuracy.Score.Wirtinger.Average

/-!
# The coefficient generator and its trace correction

This is the right-translation operator on ordered column words.
Linear dependence of monomials is immaterial to the following matrix
identities on the full coefficient space.
-/

open Matrix QIT QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}

def generator (q : ℕ) (B : CMatrix I) := ∑ t : Fin q, site 1 B t

theorem reference_entry (A : CMatrix I) (i j a b : I) :
    (A * elementary i j * A) a b = A a i * A j b := by
  rw [Matrix.mul_assoc]
  simp [elementary, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul,
    mul_ite, Finset.sum_ite_irrel]

theorem generator_site (A : CMatrix I) (t : Fin q) :
    ∑ i, ∑ j, elementary i j ⊗ₖ site 1 (A * elementary i j * A) t =
      (Aᵀ ⊗ₖ (1:CMatrix (Words q I))) * port 1 t * (Aᵀ ⊗ₖ (1:CMatrix (Words q I))) := by
  simp only [port, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y
  have he (i j a b : I) : (Aᵀ * unit i j * Aᵀ) a b = A i a * A b j :=
    reference_entry Aᵀ i j a b
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, site_entry, he, reference_entry]
  simp [elementary, unit, Matrix.single_apply, ite_mul, mul_ite, ite_and, Finset.sum_ite_irrel]

theorem generator_transfer [Nonempty I] (A : CMatrix I) (q : ℕ) :
    ∑ i, ∑ j, elementary i j ⊗ₖ generator q (A * elementary i j * A) =
      (Fintype.card I : ℂ) • ((Aᵀ ⊗ₖ (1:CMatrix (Words q I))) * Γ I q *
        (Aᵀ ⊗ₖ (1:CMatrix (Words q I)))) := by
  have he : bellInsert (1:CMatrix I) q = (Fintype.card I : ℂ) • Γ I q := by
    rw [bell_transfer 1 1 (by simp), metric_one, Matrix.mul_one]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← he, bellInsert_ports]
  simp only [generator, kron_sum, Matrix.mul_sum, Matrix.sum_mul, ← generator_site]
  rw [Finset.sum_comm (f := fun t i =>
    ∑ j, elementary i j ⊗ₖ site 1 (A * elementary i j * A) t)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem generator_center (A : CMatrix I) (q : ℕ) (i j : I) :
    generator q (A * center (elementary i j) * A) =
      generator q (A * elementary i j * A) -
        ((elementary i j).trace / Fintype.card I) • generator q (A*A) := by
  simp only [center, scalar, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, generator, site_sub, site_smul, Finset.sum_sub_distrib, Finset.smul_sum]

theorem generator_correction (A : CMatrix I) (q : ℕ) :
    ∑ i, ∑ j, elementary i j ⊗ₖ (((elementary i j).trace / Fintype.card I) • generator q (A*A)) =
      (Fintype.card I : ℂ)⁻¹ • ((1:CMatrix I) ⊗ₖ generator q (A*A)) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, trace_elementary,
    smul_eq_mul, ite_div, zero_div, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, diagonal_sum, one_div]
  ring

theorem generator_score [Nonempty I] (A : CMatrix I) (q : ℕ) :
    let k := (Fintype.card I : ℂ)
    let R := Aᵀ ⊗ₖ (1:CMatrix (Words q I))
    k⁻¹ • (∑ i, ∑ j, elementary i j ⊗ₖ generator q (A * center (elementary i j) * A)) =
      R * Γ I q * R - (k^2)⁻¹ • ((1:CMatrix I) ⊗ₖ generator q (A*A)) := by
  dsimp only
  simp only [generator_center, kron_sub, Finset.sum_sub_distrib, generator_transfer,
    generator_correction, smul_sub, smul_smul, sq, _root_.mul_inv,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0),
    one_smul]

theorem generator_bounds {C : CMatrix I} (hc : (1/2:ℝ) • (1:CMatrix I) ≤ C) (q : ℕ) :
    0 ≤ generator q C⁻¹ ∧ generator q C⁻¹ ≤ (2*q:ℝ) • (1:CMatrix (Words q I)) := by
  have hd := positive_definite (by norm_num : (0:ℝ)<1/2) hc
  constructor
  · exact Finset.sum_nonneg fun t _ =>
      site_nonneg (zero_le_one' (CMatrix I)) hd.inv.posSemidef.nonneg t
  · have he := sum_site_le (zero_le_one' (CMatrix I))
      (inv_bound (by norm_num : (0:ℝ)<1/2) hc) q
    norm_num [power_one, mul_comm] at he
    simpa only [generator, mul_comm] using he

end QuantumSwitch.Accuracy.Score.Wirtinger
