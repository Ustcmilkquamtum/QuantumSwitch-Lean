import Accuracy.Optimal.Outcome.Cone
import Accuracy.Optimal.Moments.Targets

/-! # Rescaling finite collections of effects -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Outcome

open MeasureTheory
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048

variable {Ω : Type} {X : Register} {B : ℝ}

def FiniteTest (A : Ω → CMatrix X) (p : Ω → ℝ) (B : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ), (∀ i, 0 ≤ w i) →
    (∑ i, w i • A (z i)) ≤ 1 → ∑ i, w i * p (z i) ≤ B

variable {A : Ω → CMatrix X} {p : Ω → ℝ}

theorem FiniteTest.raw (h : FiniteTest A p B) (hA : ∀ z, 0 ≤ A z)
    (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 < t) (hle : ‖∑ i, w i • A (z i)‖ ≤ t) :
    ∑ i, w i * p (z i) ≤ t*B := by
  let D := ∑ i, w i • A (z i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => smul_nonneg (hw i) (hA _)
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  have hs : (∑ i, (t⁻¹*w i) • A (z i)) ≤ 1 := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (smul_nonneg ht' hD)).mp
    rw [norm_smul,Real.norm_of_nonneg ht',inv_mul_le_iff₀ ht,mul_one]
    exact hle
  have hu := h ι z _ (fun i => mul_nonneg ht' (hw i)) hs
  simp_rw [mul_assoc] at hu
  rwa [← Finset.mul_sum,inv_mul_le_iff₀ ht] at hu

theorem FiniteTest.bound (h : FiniteTest A p B) (hA : ∀ z, 0 ≤ A z)
    (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * p (z i) ≤ ‖∑ i, w i • A (z i)‖*B := by
  let f : ℝ → ℝ := fun t => t*B
  let t := ‖∑ i, w i • A (z i)‖
  have hh : IsClosed {r : ℝ | (∑ i, w i * p (z i)) ≤ f r} :=
    isClosed_le continuous_const (by unfold f; fun_prop)
  have hi : Set.Ioi t ⊆ {r : ℝ | (∑ i, w i * p (z i)) ≤ f r} :=
    fun _ hr => h.raw hA ι z w hw (lt_of_le_of_lt (norm_nonneg _) hr) (le_of_lt hr)
  exact closure_minimal hi hh (show t ∈ closure (Set.Ioi t) by simp [closure_Ioi])

theorem FiniteTest.single (h : FiniteTest A p B) (hA : ∀ z, 0 ≤ A z) (z : Ω) :
    p z ≤ ‖A z‖*B := by
  simpa using h.bound hA Unit (fun _ => z) (fun _ => 1) (fun _ => zero_le_one)

end QuantumSwitch.Accuracy.Optimal.Outcome
