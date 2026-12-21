import Accuracy.Optimal.Precision.Program.Shift

/-! # The gain on the star code, before the input retraction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

def bonus (K : ℕ) (g : Bit) (w : Fin k → ℂ) : CMatrix (Code k K) :=
  Matrix.of fun u v => if u.1 = v.1 ∧ u.2.1 = 1 ∧ v.2.1 = 1 ∧
    u.2.2.1 = g ∧ v.2.2.1 = g then (1/24:ℂ) * ray w u.2.2.2 v.2.2.2 else 0

theorem core_gram (F : Frames k K) (U : CMatrix (Data k)) (u v : Code k K) :
    pull (freshCore F U) (freshCore F U) u v =
      conj (coeff u.2.1) * coeff v.2.1 *
        (∑ e, ∑ y, conj (darkB F e y u) * darkB F e y v) +
      (bell 2 * bell 2) * overlap (starPart U u) (starPart U v) := by
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl,freshCore,coreB,Sum.elim_inl,
    Sum.elim_inr,Matrix.of_apply,map_mul,conj_bell,Fintype.sum_unique,overlap,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem star_gain (F : Frames k K) (g : Bit) (hw : lengthSq w = 1)
    (u v : Code k K) :
    (bell 2 * bell 2) * overlap (starPart (F.U.val * groupShift g w (1/13)) u)
      (starPart (F.U.val * groupShift g w (1/13)) v) =
    (bell 2 * bell 2) * overlap (bright F u) (bright F v) + bonus K g w u v := by
  rw [bright_pair,show bell 2 * bell 2 = (2:ℂ)⁻¹ by simpa using bell_sq 2]
  rcases u with ⟨a,r,i,x⟩
  rcases v with ⟨b,t,j,y⟩
  fin_cases r <;> fin_cases t <;>
    simp [-one_div,starPart,bonus,embed_pair,shifted_column F.U g hw,Matrix.one_apply]
  split_ifs <;> first | ring1 | grind

theorem fresh_pull [NeZero k] (F : Frames k K) (g : Bit) (hw : lengthSq w = 1) :
    let U := F.U.val * groupShift g w (1/13)
    pull (freshCore F U) (freshCore F U) = 1 + bonus K g w := by
  intro U
  ext u v
  rw [core_gram,show U = F.U.val * groupShift g w (1/13) by rfl,star_gain F g hw,
    ← add_assoc,← coreB_pair_split,coreB_pair,Matrix.add_apply,Matrix.one_apply]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
