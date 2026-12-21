import Accuracy.Optimal.Precision.Epoch

/-!
# Isolation and off-diagonal tests across a history register
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 32768

variable {R : ℕ}

theorem raw_effective (G : Geometry k) (c e : Bit) (D : CMatrix (Pair k))
    (r s : Reset k K) (a b : Raw k) :
    effective (G.Rᴴ * move c e D * G.R) (r,a) (s,b) =
      if r = s then rawMove G c e D a b else 0 := by
  cases a <;> cases b <;> rfl

namespace Epoch

variable (E : Epoch k K) (F : E.Flow R)

theorem step_masked (U : CMatrix (Release k)) (V : BankValue k K R)
    (G : Geometry k) (c e : Bit)
    (hm : ∀ i, Masked G c e ((F i).pull U V)) :
    ∀ m n, ∃ D : CMatrix (Pair k),
      part (Iso.back (E.step F) (U ⊗ₖ (E.advance F).value V)) m n =
        effective (G.Rᴴ * move c e D * G.R) := by
  rw [step_back]
  rintro ⟨i,m⟩ ⟨j,n⟩
  by_cases hij : i = j
  · subst j
    obtain ⟨D,hD⟩ := hm i m n
    refine ⟨D,?_⟩
    ext ⟨r,a⟩ ⟨s,b⟩
    rw [raw_effective]
    by_cases hrs : r = s
    · subst s
      simp [part,Iso.perm,prior,hD]
    · have hh : (r,i) ≠ (s,i) := by simp [hrs]
      simp [part,Iso.perm,prior,hrs,Matrix.blockDiagonal'_apply_ne _ _ _ hh]
  · refine ⟨0,?_⟩
    ext ⟨r,a⟩ ⟨s,b⟩
    have hh : (r,i) ≠ (s,j) := by simp [hij]
    rw [raw_effective,rawMove_zero]
    simp [part,Iso.perm,prior,Matrix.blockDiagonal'_apply_ne _ _ _ hh]

theorem step_emits [NeZero K] (G : Geometry k)
    (he : ∀ i, (F i).Emits G) : Compatible (E.step F) G := by
  rintro ⟨i,m⟩ ⟨⟨⟨s,j⟩,x⟩,n⟩ r
  change Signal K G (fun u v => E.step F (some u,⟨⟨(s,j),x⟩,n⟩) ((r,.inl v),⟨i,m⟩))
  by_cases hij : i = j
  · subst j
    by_cases hrs : r = s
    · subst s
      simp only [step,Iso.perm,prior,later,Matrix.of_apply,Equiv.coe_fn_mk,
        Matrix.blockDiagonal'_apply_eq]
      exact (F i).merge_emits (he i) m ⟨x,n⟩
    · have hh : (s,i) ≠ (r,i) := by simp [Ne.symm hrs]
      simp [step,Iso.perm,prior,later,Matrix.blockDiagonal'_apply_ne _ _ _ hh]
      exact signal_zero _
  · have hh : (s,j) ≠ (r,i) := by simp [Ne.symm hij]
    simp [step,Iso.perm,prior,later,Matrix.blockDiagonal'_apply_ne _ _ _ hh]
    exact signal_zero _

end Epoch

end QuantumSwitch.Accuracy.Optimal.Precision
