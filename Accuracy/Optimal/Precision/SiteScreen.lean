import Accuracy.Optimal.Precision.Conditional

/-!
# Commuting restrictions on an arbitrary collection of tape sites
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared

namespace Screen

variable {T : Type} [Fintype T] [DecidableEq T] {q : ℕ}
    (D : Fin q → CMatrix T) (I : Finset (Fin q)) (s : Fin q)

def cover : CMatrix (Words q T) :=
  kernel (fun i => if i ∈ I then D i else 1)

omit [Fintype T] in
theorem cover_empty : cover D ∅ = 1 := by
  simp [cover,kernel_one]

theorem cover_insert (h : s ∉ I) :
    cover D (insert s I) = atSite s (D s) * cover D I := by
  rw [cover,cover,← atSite_lone,kernel_comp]
  refine congrArg kernel (funext fun i => ?_)
  by_cases hs : i = s
  · subst i; simp [lone,h]
  · simp [lone,hs]

omit [Fintype T] in
theorem cover_univ : cover D Finset.univ = kernel D := by simp [cover]

theorem cover_proj (h : ∀ i, IsStarProjection (D i)) : IsStarProjection (cover D I) := by
  have hu (i) : IsStarProjection (if i ∈ I then D i else 1) := by
    split
    · exact h _
    · exact IsStarProjection.one _
  refine ⟨?_,?_⟩
  · change cover D I * cover D I = cover D I
    rw [cover,kernel_comp]
    exact congrArg kernel (funext fun i => (hu i).isIdempotentElem.eq)
  · change (cover D I)ᴴ = cover D I
    rw [cover,kernel_adjoint]
    exact congrArg kernel (funext fun i => (hu i).isSelfAdjoint)

theorem site_proj {A : CMatrix T} (h : IsStarProjection A) :
    IsStarProjection (atSite s A) := by
  have he := cover_insert (fun _ : Fin q => A) ∅ s (by simp)
  rw [cover_empty,Matrix.mul_one] at he
  rw [← he]
  exact cover_proj _ _ (fun _ => h)

theorem clip (A : CMatrix T) (h : ∀ i, IsStarProjection (D i)) :
    kernel D * atSite s A * kernel D =
      atSite s (D s * A * D s) * kernel D := by
  rw [← atSite_lone,← atSite_lone,kernel_comp,kernel_comp,kernel_comp]
  refine congrArg kernel (funext fun i => ?_)
  by_cases he : i = s
  · subst i
    simp only [lone,update_self,Matrix.mul_assoc,(h s).isIdempotentElem.eq]
  · simp [lone,he,(h i).isIdempotentElem.eq]

omit [Fintype T] in
theorem site_neg (A : CMatrix T) : atSite s (1 - A) = 1 - atSite s A := by
  ext x y
  rw [atSite_entry,Matrix.sub_apply,Matrix.sub_apply]
  have hi := atSite_entry s (1 : CMatrix T) x y
  rw [ColumnSite.site_one] at hi
  rw [hi,atSite_entry]
  split <;> simp

end Screen

end QuantumSwitch.Accuracy.Optimal.Precision
