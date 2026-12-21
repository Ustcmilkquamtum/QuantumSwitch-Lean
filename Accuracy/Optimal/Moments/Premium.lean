import Accuracy.Optimal.Moments.Law
import Accuracy.Optimal.Moments.Compression
import Accuracy.Optimal.Moments.ProbeBounds
import Accuracy.Optimal.Moments.Outside

/-! # Accounting for the finite family of exponential tests -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open Matrix QIT Shared Lower Lower.Frame Gaussian MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

theorem energy_add {X : Type} [Fintype X] (A B : CMatrix X) (v : X → ℂ) :
    energy (A+B) v = energy A v + energy B v := by
  simp only [energy,Matrix.add_mulVec,overlap_add_right,Complex.add_re]

variable {k : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℝ}
    {R : WordAct (Data k) X} {F : Sample k → CMatrix X}

def premium (p : Panel k ℓ) (R : WordAct (Data k) X) :=
  (1 : CMatrix X) + ∑ i, (‖(p.test i).det‖⁻¹)^Fintype.card (Data k) • R.act (p.test i)⁻¹

theorem Law.premium (h : Law R F) (p : Panel k ℓ) (hl : 1 ≤ ℓ) :
    Expect (fun x => p.fee x • F x) (Moments.premium p R) := by
  have ht := h.total.add (Expect.sum Finset.univ fun i =>
    h.laplace (p.test i) ((p.tested i).pd hl))
  simpa only [Panel.fee,add_smul,one_smul,Finset.sum_smul] using! ht

theorem premium_left (p : Panel k ℓ) (R : WordAct (Data k) X)
    (I : Type) [Fintype I] [DecidableEq I] :
    (1 : CMatrix I) ⊗ₖ premium p R = premium p (R.left I) := by
  rw [premium,Matrix.kronecker_add,Matrix.one_kronecker_one,premium]
  congr 1
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,Complex.real_smul,
    Finset.mul_sum,WordAct.left,mul_left_comm]

def overhead (k : ℕ) : ℝ := 1 + 4 * 9^(4*k) * (2:ℝ)^(2*k)

theorem premium_bound (p : Panel k ℓ) (hl : 1 ≤ ℓ)
    {v : X → ℂ} {B : ℝ} (hv : weight v ≤ B)
    (he : ∀ G : CMatrix (Data k), Tested ℓ G → energy (R.act G⁻¹) v ≤ B) :
    energy (premium p R) v ≤ overhead k * B := by
  have hb := (weight_nonneg _).trans hv
  rw [premium,energy_add,energy_one,energy_sum,overhead,add_mul,one_mul,mul_assoc]
  refine add_le_add hv ?_
  have hc : (Fintype.card p.I : ℝ) ≤ 4 * 9^(4*k) := by exact_mod_cast p.size
  calc
    _ ≤ ∑ _ : p.I, (2:ℝ)^(2*k) * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [energy_scalar,show Fintype.card (Data k) = 2*k by simp [Data,Bit]]
      exact (mul_le_mul_of_nonneg_left (he _ (p.tested i)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          ((p.tested i).det hl) _) hb)
    _ = (Fintype.card p.I : ℝ) * ((2:ℝ)^(2*k) * B) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem Law.weighted (h : Law R F) (p : Panel k ℓ) (hl : 1 ≤ ℓ) (a b c : ℝ) :
    Expect (fun x => (a*(b+c*p.fee x)) • F x)
      (a • (b • (1 : CMatrix X) + c • Moments.premium p R)) := by
  simpa only [add_smul,mul_smul] using
    ((h.total.scalar b).add ((h.premium p hl).scalar c)).scalar a

end QuantumSwitch.Accuracy.Optimal.Moments
