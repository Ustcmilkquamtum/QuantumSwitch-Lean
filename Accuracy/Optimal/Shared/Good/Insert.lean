import Accuracy.Optimal.Shared.Good.Trim

/-! # A single arbitrary site action changes row length by at most one -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

theorem split_site {T : Type} [Fintype T] [DecidableEq T] {s : Fin q} {t : Mask q}
    (h : s ∈ t) (A : CMatrix T) :
    masked t A = atSite s A * masked (t.erase s) A := by
  rw [ColumnSite.singleton,masked,masked,masked,Words.tensor_mul]
  congr 1
  funext i
  by_cases hi : i = s
  · subst i
    simp [h]
  simp [hi]

theorem trim_insert [NeZero k] (h : ℕ) (s : Fin q) (M : CMatrix (Release k)) :
    trim k q (h+1) * atSite s M * trim k q h = atSite s M * trim k q h := by
  rw [Matrix.mul_assoc]
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec]
  apply trim_fixed
  intro t ht v
  have hx {u : Mask q} (hs : s ∉ u) (hu : h+1 ≤ u.card) :
      masked u (factor (ray v) 1) * (atSite s M * trim k q h) = 0 := by
    rw [← Matrix.mul_assoc,
      show masked u (factor (ray v) 1) * atSite s M =
        atSite s M * masked u (factor (ray v) 1) from by
          rw [ColumnSite.singleton]
          exact (masked_disjoint (Finset.disjoint_singleton_right.mpr hs) _ _).eq,
      Matrix.mul_assoc,masked_trim h u hu v,Matrix.mul_zero]
  rw [mulVec_mulVec]
  by_cases hs : s ∈ t
  · rw [split_site hs,Matrix.mul_assoc,hx (Finset.notMem_erase _ _)
      (by rw [Finset.card_erase_of_mem hs,ht]; omega),Matrix.mul_zero,zero_mulVec]
  rw [hx hs (by omega),zero_mulVec]

theorem trim_cover [NeZero k] (h : ℕ) :
    trim k q (h+1) * trim k q h = trim k q h := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec]
  apply trim_fixed
  intro t ht v
  rw [mulVec_mulVec,masked_trim h t (by omega) v,zero_mulVec]

end QuantumSwitch.Accuracy.Optimal.Shared.Good
