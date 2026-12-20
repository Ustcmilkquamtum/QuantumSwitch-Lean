import Accuracy.Allocation.Test.Arms
import Accuracy.Blocks.Circle

/-! # First Fourier coefficient of the two tagged arms -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def tagged (a b c d : V) (z : ℂ) :=
  z • (a + z • b) - (c + z • d)

theorem circle_mul (z : Circle) : conj (z:ℂ) * (z:ℂ) = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow,Complex.ofReal_one]

theorem demodulate (a b c d : V) (z : Circle) :
    conj (z:ℂ) • tagged a b c d z =
      ((a-d) + (z:ℂ) • b) - conj (z:ℂ) • c := by
  rw [tagged,smul_sub,smul_smul,circle_mul,one_smul,smul_add,smul_smul,circle_mul,one_smul]
  abel

theorem circle_integrable {W : Type} [NormedAddCommGroup W] {f : Circle → W}
    (hf : Continuous f) : Integrable f circleLaw :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coeff_one [CompleteSpace V] (a b c d : V) :
    (∫ z : Circle, conj (z:ℂ) • tagged a b c d z ∂circleLaw) = a-d := by
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  have hi : Integrable (fun z : Circle => (z:ℂ) • b) circleLaw :=
    circle_integrable (hc.smul (continuous_const (y := b)))
  have hj : Integrable (fun z : Circle => conj (z:ℂ) • c) circleLaw :=
    circle_integrable (hc.star.smul (continuous_const (y := c)))
  have ha : Integrable (fun z : Circle => (a-d) + (z:ℂ) • b) circleLaw :=
    (integrable_const (a-d)).add hi
  have hz : (∫ z : Circle, (z:ℂ) ∂circleLaw) = 0 := by
    simpa using mean_power (show 0 < 1 by decide)
  simp_rw [demodulate]
  rw [integral_sub ha hj,
    integral_add (integrable_const _) hi,integral_smul_const,integral_smul_const,integral_conj,hz]
  simp

theorem scalar_energy (a b c d : ℂ) :
    (∫ z : Circle, ‖tagged a b c d z‖^2 ∂circleLaw) =
      ‖a-d‖^2 + ‖b‖^2 + ‖c‖^2 := by
  let p : Fin 3 → ℂ := ![-c, a-d, b]
  have h (z : Circle) : tagged a b c d z = ∑ i, p i * (z:ℂ)^(i:ℕ) := by
    simp [p,Fin.sum_univ_succ,tagged]
    ring
  simp_rw [h]
  rw [circle_square (q := 2) p]
  simp [p,Fin.sum_univ_succ]
  ring

theorem scalar_integrable (a b c d : ℂ) :
    Integrable (fun z : Circle => ‖tagged a b c d z‖^2) circleLaw := by
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  apply circle_integrable
  unfold tagged
  fun_prop

variable {X : Type} [Fintype X]

theorem tagged_mass (a b c d : Ket X) (z : Circle) :
    mass (tagged a b c d z) =
      ∑ i, ‖tagged (a i ()) (b i ()) (c i ()) (d i ()) z‖^2 := by
  rw [ket_sum]
  simp only [tagged,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply]

theorem tagged_integrable (a b c d : Ket X) :
    Integrable (fun z : Circle => mass (tagged a b c d z)) circleLaw := by
  simp_rw [tagged_mass]
  exact integrable_finsetSum _ fun _ _ => scalar_integrable _ _ _ _

theorem tagged_lower (a b c d : Ket X) :
    mass (a-d) ≤ ∫ z : Circle, mass (tagged a b c d z) ∂circleLaw := by
  simp_rw [tagged_mass]
  rw [ket_sum,integral_finsetSum _ (fun i _ => scalar_integrable (a i ()) (b i ()) (c i ()) (d i ()))]
  exact Finset.sum_le_sum fun i _ => by
    rw [Matrix.sub_apply,scalar_energy]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
