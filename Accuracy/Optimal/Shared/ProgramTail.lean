import Accuracy.Optimal.Shared.Blocks

/-!
# Controlling the hidden frame on the surviving subspace

The operator inequality is simultaneous in the coherent groups. It
allows the two groups to have different retired spans and carries the
entire dependence on the measured classical history.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T]

theorem program_upper {Z D : CMatrix T} {τ β t : ℝ} (ht : 0 < τ)
    (h : τ • Z - β • D ≤ t • (1 : CMatrix T)) :
    Z ≤ (β/τ) • D + (t/τ) • (1 : CMatrix T) := by
  have he := smul_le_smul_of_nonneg_left (sub_le_iff_le_add'.mp h) (inv_pos.mpr ht).le
  rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul,smul_add,smul_smul,smul_smul,
    inv_mul_eq_div,inv_mul_eq_div] at he

theorem survivor_upper {Z D Q : CMatrix T} {a b : ℝ} (hb : 0 ≤ b)
    (hq : IsStarProjection Q) (hd : D * Q = 0)
    (h : Z ≤ a • D + b • (1 : CMatrix T)) :
    Q * Z * Q ≤ b • (1 : CMatrix T) := by
  have he := form_mono h Q
  rw [show Qᴴ = Q from hq.isSelfAdjoint,Matrix.mul_assoc Q (_ + _),
    Matrix.add_mul,Matrix.smul_mul,hd,smul_zero,zero_add,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,hq.isIdempotentElem.eq] at he
  exact he.trans (smul_le_smul_of_nonneg_left hq.le_one hb)

omit [DecidableEq T] in
theorem program_trace {Z D : CMatrix T} (hz : 0 ≤ Z)
    (hd : D.trace.re ≤ Fintype.card T)
    {τ η : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ η) (hb : η ≤ 1/4) (R : ℕ) :
    -(Fintype.card T : ℝ) * R ≤ (τ • Z - (4 * η * R) • D).trace.re := by
  rw [trace_sub,trace_smul,trace_smul,Complex.sub_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have hp := (Complex.le_def.mp hz.posSemidef.trace_nonneg).1
  rw [Complex.zero_re] at hp
  have he : 4 * η * R * D.trace.re ≤ (R : ℝ) * Fintype.card T :=
    (mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * η * R by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by linarith))
        (Nat.cast_nonneg _))
  linarith [mul_nonneg ht hp]

theorem program_rate {k R : ℕ} (hk : k ≤ R) {A u : ℝ} (ha : 0 ≤ A) (hu : 1 ≤ u) :
    Real.exp (A*R) * Real.exp (3*k - ((2*A+10)*u*R - R)/2) ≤ Real.exp (-u*R) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have hl : (k : ℝ) ≤ R := by exact_mod_cast hk
  have hm : (R : ℝ) ≤ u*R := le_mul_of_one_le_left (by positivity) hu
  linarith [mul_le_mul_of_nonneg_left hm ha]

variable [Nonempty T] {G Ω : Type} [Fintype G] [DecidableEq G]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → CMatrix (G × T)} {D Q : Ω → G → CMatrix T} {R : ℕ} {τ η A u : ℝ}

omit [Fintype G] [DecidableEq G] in
theorem program_block_tail (hz : ∀ x, 0 ≤ Z x) (hd : ∀ x g, 0 ≤ D x g)
    (hc : ∀ x g, (D x g).trace.re ≤ Fintype.card T) (hr : Fintype.card T ≤ R)
    (ht : 0 < τ) (ha : 0 ≤ η) (hb : η ≤ 1/4) (hA : 0 ≤ A) (hu : 1 ≤ u)
    (hm : ∀ g (w : T → ℂ), lengthSq w = 1 →
      Integrable (fun x => Real.exp (τ * realForm (diagBlock (Z x) g) w -
        4 * η * R * realForm (D x g) w)) μ ∧
      (∫ x, Real.exp (τ * realForm (diagBlock (Z x) g) w -
        4 * η * R * realForm (D x g) w) ∂μ) ≤ Real.exp (A * R)) (g : G) :
    μ.real {x | ¬ diagBlock (Z x) g ≤ ((4*η*R)/τ) • D x g +
      ((2*A+10)*u*R/τ) • (1 : CMatrix T)} ≤ Real.exp (-u*R) := by
  let B (x : Ω) := τ • diagBlock (Z x) g - (4*η*R) • D x g
  have hB (x : Ω) : (B x).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (smul_nonneg ht.le (diagBlock_nonneg (hz x) g))).isHermitian.sub
      (Matrix.nonneg_iff_posSemidef.mp
        (smul_nonneg (show 0 ≤ 4*η*R by positivity) (hd x g))).isHermitian
  have he := directional_tail (μ := μ) (M := Real.exp (A * R)) hB
    (fun x => program_trace (diagBlock_nonneg (hz x) g) (hc x g) ht.le ha hb R)
    (fun w hw => by simpa only [B,realForm_sub,realForm_smul] using hm g w hw)
    ((2*A+10)*u*R)
  refine le_trans (measureReal_mono ?_) (he.trans (program_rate hr hA hu))
  exact fun x hx hh => hx (program_upper ht hh)

theorem program_norm_tail (hz : ∀ x, 0 ≤ Z x) (hd : ∀ x g, 0 ≤ D x g)
    (hc : ∀ x g, (D x g).trace.re ≤ Fintype.card T)
    (hq : ∀ x g, IsStarProjection (Q x g)) (he : ∀ x g, D x g * Q x g = 0)
    (hr : Fintype.card T ≤ R) (ht : 0 < τ) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (hA : 0 ≤ A) (hu : 1 ≤ u)
    (hm : ∀ g (w : T → ℂ), lengthSq w = 1 →
      Integrable (fun x => Real.exp (τ * realForm (diagBlock (Z x) g) w -
        4 * η * R * realForm (D x g) w)) μ ∧
      (∫ x, Real.exp (τ * realForm (diagBlock (Z x) g) w -
        4 * η * R * realForm (D x g) w) ∂μ) ≤ Real.exp (A * R)) :
    μ.real {x | (Fintype.card G : ℝ) * ((2*A+10)*u*R/τ) <
      ‖blocks (Q x) * Z x * blocks (Q x)‖} ≤
        (Fintype.card G : ℝ) * Real.exp (-u*R) := by
  let E (g : G) := {x | ¬ diagBlock (Z x) g ≤ ((4*η*R)/τ) • D x g +
    ((2*A+10)*u*R/τ) • (1 : CMatrix T)}
  have hu' : 0 ≤ u := by linarith
  have hl : 0 ≤ (2*A+10)*u*R/τ := by positivity
  refine le_trans (measureReal_mono (s₂ := ⋃ g, E g) ?_)
    ((measureReal_iUnion_fintype_le E).trans ?_)
  · intro x hx
    by_contra hn
    have hb' (g : G) : ¬ x ∈ E g := fun h => hn (Set.mem_iUnion.mpr ⟨g,h⟩)
    exact (compressed_norm (hz x) (hq x) hl
      (fun g => survivor_upper hl (hq x g) (he x g) (not_not.mp (hb' g)))).not_gt hx
  · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun g _ =>
        program_block_tail hz hd hc hr ht ha hb hA hu hm g)

theorem inverse_rate {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/4) :
    (1-a)⁻¹ ≤ Real.exp (2*a) := by
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-a)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*a))
    (show 0 ≤ 1-a by linarith)
  nlinarith [mul_nonneg ha (show 0 ≤ 1-2*a by linarith)]

theorem program_moment_cost {k : ℕ} (hr : k ≤ R) (hta : 0 ≤ τ) (htb : τ ≤ 1/4)
    (hb : η ≤ 1/4) :
    ((1-τ)⁻¹)^(2*k) * Real.exp (2*η*R) ≤ Real.exp (2*R) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1-τ))
      (inverse_rate hta htb) (2*k)) (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hk : (k : ℝ) ≤ R := by exact_mod_cast hr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right htb (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) R)]

end QuantumSwitch.Accuracy.Optimal.Shared
