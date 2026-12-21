import Accuracy.Optimal.Moments.SignState

/-! # Filtering a sum of transfer marks by parity -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

theorem tint_pair (u v : Tape k q) (h : ∀ j, j ≠ s → u j = v j) :
    star (tint I u) * tint I v = star (phase I s (u s)) * phase I s (v s) := by
  rw [tint,tint,show star (∏ i, phase I i (u i)) = ∏ i, star (phase I i (u i)) from
    map_prod (starRingEnd ℂ) _ _,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_single s (fun b _ hb => ?_) (by simp)
  rw [h b hb,phase_unit]

theorem mark_pair (x i j : Fin k) (v : Fin k → ℂ) (hne : c ≠ e) (u w : Release k) :
    (star (phase I s u)*phase I s w)*mark c e x v i j u w =
      (if s ∈ I then 1 else -1)*mark c e x v i j u w := by
  simp only [mark,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [phase,phase,opposite I s hne]
  simp

theorem site_pair (x i j : Fin k) (v : Fin k → ℂ) (hne : c ≠ e) (u w : Tape k q) :
    (star (tint I u)*tint I w)*atSite s (mark c e x v i j) u w =
      (if s ∈ I then 1 else -1)*atSite s (mark c e x v i j) u w := by
  rw [atSite_entry]
  split
  · rename_i h
    rw [tint_pair I s u w h,mul_one,mark_pair I s x i j v hne]
  simp

def sectionOp (X : Register) (c e : Bit) (x : Fin k) (v : Fin k → ℂ) (i j : Fin k) :=
  (∑ s ∈ I, atSite s (mark c e x v i j)) ⊗ₖ (1 : CMatrix X)

theorem section_entry (x i j : Fin k) (v : Fin k → ℂ) (hne : c ≠ e)
    (u w : Tape k q × X) :
    2 * sectionOp I X c e x v i j u w =
      totalMark q X c e x v i j u w +
        (star (tint I u.1)*tint I w.1)*totalMark q X c e x v i j u w := by
  simp only [sectionOp,totalMark,collectiveOp,Matrix.kroneckerMap_apply,Matrix.sum_apply,
    ← mul_assoc,← add_mul]
  congr 1
  have hf : I = Finset.univ.filter (fun t => t ∈ I) := by ext; simp
  conv_lhs => rw [hf,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [site_pair I t x i j v hne]
  split <;> ring


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
