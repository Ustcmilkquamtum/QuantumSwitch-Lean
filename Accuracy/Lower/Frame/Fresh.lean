import Accuracy.Lower.Frame.Decode

/-!
# Fresh-coordinate identity

An arbitrary local test after the raw query splits into two orthogonal
experiments. In the first the X input to the test is a uniform basis
coordinate independent of the previous state. In the second Y is
uniform and independent. We prove the exact finite sum of squared norms.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {R S : Type} [Fintype R] [Fintype S] {k : ℕ}

def seedX (d : Bit) (v : R × Target k → ℂ) (j : Fin k) : R × Pair k → ℂ :=
  fun p => if j = p.2.1 then v (p.1,0,d,p.2.2) else 0

def seedY (d : Bit) (v : R × Target k → ℂ) (j : Fin k) : R × Pair k → ℂ :=
  fun p => if j = p.2.2 then v (p.1,1,d,p.2.1) else 0

private theorem raw_apply (V : Basis k) (d : Bit) (p : Pair k) (y : Target k)
    (v : Target k → ℂ) :
    (∑ x, rawQuery V d p y x * v x) =
      bell k * (ket (1,d,p.1) y * v (0,d,p.2) + out V d p.2 y * v (1,d,p.1)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, rawQuery, ite_mul]
  ring

omit [Fintype S] in
private theorem seen_apply (V : Basis k) (d : Bit) (M : Matrix S (R × Pair k) ℂ)
    (v : R × Target k → ℂ) (s : S) (y : Target k) :
    (seen (rawQuery V d) M *ᵥ v) (s,y) =
      ∑ r, ∑ p, M s (r,p) *
        (bell k * (ket (1,d,p.1) y * v (r,0,d,p.2) + out V d p.2 y * v (r,1,d,p.1))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [seen, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← raw_apply V d p y (fun x => v (r,x)), Finset.mul_sum]
  simp only [mul_assoc]

omit [Fintype S] in
theorem seen_split (V : Basis k) (d : Bit) (M : Matrix S (R × Pair k) ℂ)
    (v : R × Target k → ℂ) (s : S) :
    (fun y => (seen (rawQuery V d) M *ᵥ v) (s,y)) =
      bell k • ((∑ j, (M *ᵥ seedX d v j) s • ket (1,d,j)) +
        (∑ j, (M *ᵥ seedY d v j) s • out V d j)) := by
  funext y
  rw [seen_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, seedX, seedY, Finset.sum_mul, mul_ite, ite_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    simp
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    conv => rhs; rw [Finset.sum_comm]
    simp
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem synth_weight {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (u : I → A → ℂ) (hu : ∀ i j, overlap (u i) (u j) = if i = j then 1 else 0)
    (w : I → ℂ) : weight (∑ i, w i • u i) = weight w := by
  apply Complex.ofReal_injective
  rw [← overlap_self, ← overlap_self w, overlap_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [overlap_sum_right]
  simp [overlap_smul_left, overlap_smul_right, hu, mul_comm]

theorem bell_norm_sq (k : ℕ) : ‖bell k‖ ^ 2 = (k : ℝ)⁻¹ := by
  simp only [bell, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fresh_score (V : Basis k) (d : Bit) (M : Matrix S (R × Pair k) ℂ)
    (v : R × Target k → ℂ) :
    weight (seen (rawQuery V d) M *ᵥ v) =
      (k : ℝ)⁻¹ * ((∑ j, weight (M *ᵥ seedX d v j)) +
        (∑ j, weight (M *ᵥ seedY d v j))) := by
  rw [weight_prod]
  have hz (s : S) :
      overlap (∑ j, (M *ᵥ seedX d v j) s • ket (1,d,j))
        (∑ j, (M *ᵥ seedY d v j) s • out V d j) = 0 := by
    rw [overlap_sum_left]
    simp [overlap_sum_right, overlap_smul_left, overlap_smul_right]
  simp_rw [seen_split, weight_scale, bell_norm_sq, weight_add_orthogonal (hz _),
    synth_weight (fun j : Fin k => ket ((1 : Fin 3),d,j)) (by intros; simp),
    synth_weight (out V d) (by intros; simp)]
  simp only [weight, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2 <;> exact Finset.sum_comm

end QuantumSwitch.Accuracy.Lower.Frame
