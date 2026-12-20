import Accuracy.Score.Loss

/-!
# Dephased failure patterns and their discarded parts

Only the erasure pattern is kept in the outer classical sum. The columns
indexed by B are traced out *within* each pattern. No decoupling condition
is imposed on a particular column or on an inaccessible public register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

structure Family (I : Type) where
  J : Type
  [finiteJ : Fintype J]
  B : J → Type
  [finiteB : ∀ j, Fintype (B j)]
  m : J → ℕ
  q : J → ℕ
  F : ∀ j, B j → Branch I (m j) (q j)

attribute [instance] Family.finiteJ Family.finiteB

namespace Family
variable (D : Family I)

abbrev Weights := ∀ j, CMatrix (Words (D.m j) I)

def record (K L : CMatrix I) (j : D.J) := failure (D.F j) K L
def passed (α : ℝ) (K L : CMatrix I) (j : D.J) := failure (keep α (D.F j)) K L
def removed (α : ℝ) (K L : CMatrix I) (j : D.J) := failure (project α (D.F j)) K L

def short (β : ℝ) : Finset D.J :=
  Finset.univ.filter fun j => (D.m j : ℝ) ≤ β * (Fintype.card I : ℝ)^2

def indices (β : ℝ) : Finset (Σ j, D.B j) :=
  (D.short β).sigma fun _ => Finset.univ

def surviving (α : ℝ) (jb : Σ j, D.B j) : Branch I (D.m jb.1) (D.q jb.1) :=
  keep α (D.F jb.1) jb.2

def projected (α β : ℝ) (K L : CMatrix I) : CMatrix I :=
  ∑ j ∈ D.short β, partialTraceB (D.passed α K L j)

theorem physical_eq (α β : ℝ) (K L : CMatrix I) :
    physical (m := fun jb : Σ j, D.B j => D.m jb.1) (q := fun jb => D.q jb.1)
      (D.surviving α) (D.indices β) K L = D.projected α β K L := by
  rw [physical, indices, Finset.sum_sigma, projected]
  exact Finset.sum_congr rfl fun j _ => (marginal_sum
    (fun b => recordState (keep α (D.F j) b) K L) Finset.univ).symm

theorem projected_trace (α β : ℝ) (K L : CMatrix I) :
    (D.projected α β K L).trace.re =
      ∑ j ∈ D.short β, (D.passed α K L j).trace.re := by
  simp only [projected, Matrix.trace_sum, partialTraceB_trace, Complex.re_sum]

omit [DecidableEq I] in
theorem short_iff {j : D.J} {β : ℝ} :
    j ∈ D.short β ↔ (D.m j : ℝ) ≤ β * (Fintype.card I : ℝ)^2 := by
  simp [short]

variable {D} {K L : CMatrix I} {p w z α β : ℝ} {ℓ : ℕ} {W : D.Weights}

structure Approx (D : Family I) (K L : CMatrix I) (p w z : ℝ) (ℓ : ℕ) (W : D.Weights) : Prop where
  positive : ∀ j, 0 ≤ W j
  mass : ∑ j, (D.record K L j).trace.re ≤ 3*p
  weights : ∑ j, (W j).trace.re ≤ 2
  close : |∑ j, (W j).trace.re - w| ≤ 6*p
  tail : ∑ j, D.m j * (W j).trace.re ≤ 4 * ℓ * p
  error : ∑ j, traceNorm (excess L (D.record K L j) (W j)) ≤ z

namespace Approx

theorem weight_nonneg (h : D.Approx K L p w z ℓ W) (j : D.J) :
    0 ≤ (W j).trace.re :=
  (Complex.nonneg_iff.mp (h.positive j).posSemidef.trace_nonneg).1

theorem mass_short (h : D.Approx K L p w z ℓ W) (β : ℝ) :
    ∑ j ∈ D.short β, (D.record K L j).trace.re ≤ 3*p :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
    (Complex.nonneg_iff.mp (failure_nonneg (D.F j) K L).posSemidef.trace_nonneg).1)).trans h.mass

theorem weights_short (h : D.Approx K L p w z ℓ W) (β : ℝ) :
    ∑ j ∈ D.short β, (W j).trace.re ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => h.weight_nonneg j)).trans h.weights

theorem error_short (h : D.Approx K L p w z ℓ W) (β : ℝ) :
    ∑ j ∈ D.short β, traceNorm (excess L (D.record K L j) (W j)) ≤ z :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => traceNorm_nonneg _)).trans h.error

theorem close_short [Nonempty I] (h : D.Approx K L p w z ℓ W) (hb : 0 < β) :
    |∑ j ∈ D.short β, (W j).trace.re - w| ≤ 6*p + 4 * ℓ * p / (β * (Fintype.card I : ℝ)^2) := by
  classical
  let t := Finset.univ \ D.short β
  have ht : 0 ≤ ∑ j ∈ t, (W j).trace.re :=
    Finset.sum_nonneg fun j _ => h.weight_nonneg j
  have hs : ∑ j ∈ t, (W j).trace.re ≤ 4 * ℓ * p / (β * (Fintype.card I : ℝ)^2) := by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    refine (Finset.sum_le_sum (g := fun j => (D.m j : ℝ) * (W j).trace.re) ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (h.weight_nonneg j))).trans h.tail)
    intro j hj
    have hj' := (Finset.mem_sdiff.mp hj).2
    rw [D.short_iff] at hj'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hj') (h.weight_nonneg j)
  have he : ∑ j, (W j).trace.re = ∑ j ∈ t, (W j).trace.re +
      ∑ j ∈ D.short β, (W j).trace.re :=
    (Finset.sum_sdiff (Finset.subset_univ _) |>.symm)
  have hc := abs_le.mp h.close
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Approx
end Family
end QuantumSwitch.Accuracy.Score
