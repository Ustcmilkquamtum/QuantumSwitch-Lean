import Accuracy.Lower.Rare.ActiveEffect

/-!
# Inserting the enabled projection and the bit flip

The squared norm factor p is paid at the selected physical positions.
All other spectator coordinates are unrestricted.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Bound weight_prod weight_scale)
open scoped Kronecker Matrix.Norms.L2Operator

variable {k : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (P : Probability) (l : Bit)

theorem label_bound : Bound P.p (labelGate P l true) := by
  apply diagonal_bound _ (fun x => P.amplitude (enabled l x.1) true ^ 2)
  · intro x
    cases h : enabled l x.1
    · simpa [Probability.amplitude] using P.nonneg
    · simp [Probability.amplitude,Probability.root_sq]
  · ext x y
    rw [label_gram,Matrix.diagonal_apply]

theorem packet (D : CMatrix I) :
    labelGate P l true ⊗ₖ D =
      (labelGate P l true ⊗ₖ (1 : CMatrix I)) * ((1 : CMatrix Label) ⊗ₖ D) := by
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem packet_bound {D : CMatrix I} {a : ℝ} (h : Bound a D) :
    Bound (P.p * a) (labelGate P l true ⊗ₖ D) := by
  rw [packet]
  exact h.tensor_left.comp (label_bound P l).tensor_right P.nonneg

theorem norm_sq_of_bound {D : CMatrix I} {a : ℝ} (h : Bound a D) (ha : 0 ≤ a) :
    ‖D‖^2 ≤ a := by
  have ht : Bound ((Real.sqrt a)^2) D := by rwa [Real.sq_sqrt ha]
  have hk := pow_le_pow_left₀ (norm_nonneg _) (ht.norm_le (Real.sqrt_nonneg _)) 2
  rwa [Real.sq_sqrt ha] at hk

theorem packet_norm {D : CMatrix I} {a : ℝ} (h : Bound a D) (ha : 0 ≤ a) :
    ‖labelGate P l true ⊗ₖ D‖^2 ≤ P.p * a :=
  norm_sq_of_bound (packet_bound P l h) (mul_nonneg P.nonneg ha)

omit [DecidableEq I] in
theorem sum_packet (D : I → CMatrix (Fin k)) (u : I → ℂ) :
    (∑ i, u i • gate P l true (D i)) = labelGate P l true ⊗ₖ (∑ i, u i • D i) := by
  ext x y
  simp only [gate_tensor,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def exchange (I J : Type) : I × Label × J ≃ Label × I × J where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun y := (y.2.1,y.1,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem sum_bundle (D : I → CMatrix (Fin k)) (G : I → CMatrix J) :
    (∑ i, G i ⊗ₖ gate P l true (D i)) =
      (labelGate P l true ⊗ₖ (∑ i, G i ⊗ₖ D i)).submatrix
        (exchange J (Fin k)) (exchange J (Fin k)) := by
  ext x y
  simp only [gate_tensor,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.mul_sum,exchange,Equiv.coe_fn_mk]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] in
theorem bound_scale (a : ℝ) {D : CMatrix I} {b : ℝ} (hb : Bound b D) (ha : a^2 ≤ 1)
    (hn : 0 ≤ b) : Bound b ((a : ℂ) • D) := by
  apply (hb.scalar _).mono
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left hn ha

end QuantumSwitch.Accuracy.Lower.Rare
