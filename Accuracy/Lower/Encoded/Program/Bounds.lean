import Accuracy.Lower.Encoded.Program.Identity
import Accuracy.Lower.Encoded.Program.Tail

/-!
# Global and projected norms of the controlled Bell family
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young
variable {k m j : ℕ} [NeZero k]

set_option synthInstance.maxSize 4096

theorem basic_size :
    Limited ((k:ℝ)*m) (basic (Fin k) m) := by
  have hb : Bound (m:ℝ) (contraction (Fin k) m *
      ((1 : CMatrix (Fin k)) ⊗ₖ (1 : CMatrix (Words m (Fin k))))) := by
    rw [Matrix.one_kronecker_one,Matrix.mul_one]
    exact contraction_bound
  have hh := basic_filtered_bound _ hb
  have he : filtered (basic (Fin k) m) 1 = basic (Fin k) m := by
    funext i
    rw [filtered,Matrix.one_kronecker_one,Matrix.mul_one]
  simpa only [Fintype.card_fin,projector_one,he] using hh

theorem basic_cut (hj : 0 < j) :
    Limited ((k:ℝ)*(1+(j:ℝ)/k))
      (filtered (basic (Fin k) m) (projector (rowCut (Fin k) m j))) := by
  simpa only [Fintype.card_fin] using basic_filtered_bound _
    (contraction_cut (T := Fin k) (m := m) j hj)

theorem attempt_size (hm : 0 < m) (τ : Probability) :
    Limited (((k:ℝ)^2)^2) (attempt k m τ) := by
  have hh := (controlled_size _ τ (basic_size (k := k) (m := m)) (by positivity)).scale
    ((k : ℂ)/m)
  rw [norm_div,Complex.norm_natCast,Complex.norm_natCast] at hh
  apply hh.mono
  have hn : (m:ℝ) ≠ 0 := by positivity
  calc
    _ = τ.p * ((k:ℝ)^2)^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) τ.le_one

theorem attempt_cut (hj : 0 < j) (τ : Probability) :
    Limited (τ.p * (((k:ℝ)^2/m) * (1 + (j:ℝ)/k))^2)
      (filtered (attempt k m τ) (rowProject k m j)) := by
  have hh := (controlled_size _ τ (basic_cut (k := k) (m := m) hj)
    (by positivity)).scale ((k : ℂ)/m)
  have he : filtered (attempt k m τ) (rowProject k m j) = fun i =>
      ((k : ℂ)/m) • controlled
        (filtered (basic (Fin k) m) (projector (rowCut (Fin k) m j))) τ i := by
    rw [← controlled_filter]
    funext i
    rw [filtered,filtered,attempt,rowProject,Matrix.smul_mul]
  rw [he]
  rw [norm_div,Complex.norm_natCast,Complex.norm_natCast] at hh
  apply hh.mono
  exact le_of_eq (by ring)

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
