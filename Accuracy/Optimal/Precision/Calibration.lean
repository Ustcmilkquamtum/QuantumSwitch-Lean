import Accuracy.Optimal.Precision.Transfer

/-!
# Exact cancellation at one marked A test

The orientation in a physical slot and the auxiliary label of a
released test need not coincide. Both auxiliary indices are averaged
with the earlier history fixed. Endpoint and private rotations are
contracted before any subsequent sum over histories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def unit (p q : Pair k) : CMatrix (Pair k) := Matrix.single p q 1

theorem units_expand (L R : CMatrix (Pair k)) (p q : Pair k) :
    ∑ i, ∑ j, (L i p * conj (R j q)) • unit i j = L * unit p q * Rᴴ := by
  ext i j
  simp [unit, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and,
    mul_ite, ite_mul]

theorem move_sum {I : Type} (s : Finset I) (f : I → CMatrix (Pair k)) (c d : Bit) :
    (∑ i ∈ s, move c d (f i)) = move c d (∑ i ∈ s, f i) := by
  ext u v
  by_cases h : u.1 = c ∧ v.1 = d <;> simp [move,Matrix.sum_apply,h]

theorem move_scale (z : ℂ) (D : CMatrix (Pair k)) (c d : Bit) :
    move c d (z • D) = z • move c d D := by
  ext u v
  simp [move,Matrix.smul_apply,mul_ite]

/-- The matrix left by the two transposed endpoint rotations and the
two test matrices, in the inverse-filtered record coordinates. -/
def calibrated (O : Angles k K) (C : Fin K → CMatrix (Pair k))
    (a : Tag K) (D : CMatrix (Pair k)) : CMatrix (Pair k) :=
  ((O a.1).valᴴ * C a.1)ᴴ * D * ((O a.2).valᴴ * C a.2)

theorem calibration_sum (O : Angles k K) (C : Fin K → CMatrix (Pair k))
    (h : (∑ a, (O a).valᴴ * C a) = (K : ℂ) • 1) (D : CMatrix (Pair k)) :
    ∑ a : Tag K, calibrated O C a D = ((K : ℂ)^2) • D := by
  rw [Fintype.sum_prod_type]
  have he :
      (∑ a, ∑ b, calibrated O C (a,b) D) =
        (∑ a, (O a).valᴴ * C a)ᴴ * D * (∑ b, (O b).valᴴ * C b) := by
    simp only [calibrated, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
    rw [Finset.sum_comm]
  rw [he,h,Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]
  simp

theorem calibration_test (G : Geometry k) (O : Angles k K)
    (C : Fin K → CMatrix (Pair k)) (a : Tag K) {δ : ℂ} (hδ : δ ≠ 0)
    (D : CMatrix (Pair k)) :
    (testA G C a δ)ᴴ * ((conj δ * δ)⁻¹ • move 0 1
      ((O a.1).val * D * (O a.2).valᴴ)) * testA G C a δ =
      G.Rᴴ * move 0 1 (calibrated O C a D) * G.R := by
  rw [testA_reciprocal G C a hδ]
  simp only [calibrated,angle_zero, angle_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The inverse probability and K² normalization cancel exactly. -/
theorem calibration_average [NeZero K] (G : Geometry k) (O : Angles k K)
    (C : Fin K → CMatrix (Pair k))
    (h : (∑ a, (O a).valᴴ * C a) = (K : ℂ) • 1)
    {δ : ℂ} (hδ : δ ≠ 0) (D : CMatrix (Pair k)) :
    ((K : ℂ)^2)⁻¹ • (∑ a : Tag K, (testA G C a δ)ᴴ *
      ((conj δ * δ)⁻¹ • move 0 1 ((O a.1).val * D * (O a.2).valᴴ)) * testA G C a δ) =
      G.Rᴴ * move 0 1 D * G.R := by
  simp only [calibration_test G O C _ hδ]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, move_sum, calibration_sum O C h,
    move_scale,Matrix.mul_smul,Matrix.smul_mul]
  exact inv_smul_smul₀ (pow_ne_zero 2 (by exact_mod_cast NeZero.ne K)) _

/-- The two matrix-unit sums produced by rotating the endpoint vectors. -/
theorem weighted_unit_mark (G : Geometry k) (O : Angles k K)
    (C : Fin K → CMatrix (Pair k)) (a : Tag K) (δ : ℂ) (p q : Pair k) :
    (∑ i, ∑ j, ((O a.1).val i p * conj ((O a.2).val j q)) •
      ((testA G C a δ)ᴴ * ((conj δ * δ)⁻¹ • move 0 1 (unit i j)) * testA G C a δ)) =
      (testA G C a δ)ᴴ * ((conj δ * δ)⁻¹ • move 0 1
        ((O a.1).val * unit p q * (O a.2).valᴴ)) * testA G C a δ := by
  rw [← units_expand]
  simp only [← move_sum, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, move_scale,
    Matrix.smul_mul, Matrix.mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end QuantumSwitch.Accuracy.Optimal.Precision
