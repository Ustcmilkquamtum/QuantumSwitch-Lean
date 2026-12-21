import Accuracy.Optimal.Moderate.QueryD

/-! # The simultaneous row cost of one rare derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} [NeZero k]

omit [NeZero k] in
theorem rawSlope_eq (G : Geometry k) (p : ℝ) (V : Basis k) (c d : Bit)
    (r : Pair k) (e : Private k) (y u : Target k) :
    rawSlope G p V c d r e y u =
      if u.1 = 1 ∧ d = u.2.1 then
        (bell k * coeff p) * (out V c r.1 y * left (G.recVec 1 u.2.2 r.2) e)
      else 0 := by
  rcases e with e | e
  · by_cases h : u.1 = 1
    · simp [rawSlope,h,active,Geometry.recVec,left,mul_left_comm,mul_assoc]
    · simp [rawSlope,h]
  · simp [rawSlope,left]

omit [NeZero k] in
theorem tangent_row_apply (G : Geometry k) (p : ℝ) (V : Basis k) (c d : Bit)
    (v : Pair k × Target k → ℂ) :
    rowTable (T := Wire k) (tangent G p V c d) *ᵥ v =
      (bell k * coeff p) • ((G.emit V c 1) *ᵥ
        ((traceless k ⊗ₖ (1 : CMatrix (Fin k))) *ᵥ restrictStage d v)) := by
  funext z
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, rowTable, Matrix.of_apply, tangent, Finset.sum_apply,
    Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, rawSlope_eq, smul_eq_mul,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, restrictStage, Geometry.emit,
    Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have hc (l : Pair k) : (∑ t : Target k, ∑ r,
      traceless k r l * (if t.1 = 1 ∧ d = t.2.1 then (bell k * coeff p) *
        (out V c r.1 z.2 * left (G.recVec 1 t.2.2 r.2) z.1) else 0) * v (l,t)) =
      ∑ x : Fin k, ∑ r, traceless k r l * ((bell k * coeff p) *
        (out V c r.1 z.2 * left (G.recVec 1 x r.2) z.1)) * v (l,1,d,x) := by
    simp [Fintype.sum_prod_type, ite_and, mul_ite, ite_mul]
  simp_rw [hc]
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro x _
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp [mul_ite, ite_mul, mul_left_comm, mul_comm]

theorem tangent_row (G : Geometry k) {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (c d : Bit) :
    Bound (p / k) (rowTable (T := Wire k) (tangent G p V c d)) := by
  intro v
  have hc : ‖coeff p‖ ^ 2 = p := by
    simp [coeff, Real.norm_eq_abs, Real.sq_sqrt hp]
  rw [tangent_row_apply, weight_scale, iso_weight (G.emit_iso V c 1), norm_mul,mul_pow,
    bell_norm_sq, hc, mul_comm _ p, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((traceless_bound.tensor_right (restrictStage d v)).trans
      (by rw [one_mul]; exact restrict_stage_le d v)) (by positivity)


end QuantumSwitch.Accuracy.Optimal.Moderate
