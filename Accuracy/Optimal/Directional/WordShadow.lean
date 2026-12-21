import Accuracy.Optimal.Directional.Shadow

/-! # Distinct sites are orthogonal when their one-site pullbacks vanish -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

namespace Shadow

variable {X Y Z : Type} (s : Shadow X Y Z)

def words (n : ℕ) : Shadow (Words n X) (Words n Y) (Words n Z) where
  keep x i := s.keep (x i)
  other x i := s.other (x i)
  unique h h' := funext fun i => s.unique (congrFun h i) (congrFun h' i)

variable [DecidableEq Z]

theorem words_pull (A : Fin n → CMatrix Y) :
    (s.words n).pull (Words.tensor A) = Words.tensor (fun i => s.pull (A i)) := by
  ext x y
  rw [pull_entry,Words.tensor_entry]
  by_cases h : (s.words n).other x = (s.words n).other y
  · rw [ite_eq_left h,Words.tensor_entry]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem words_power (n : ℕ) (A : CMatrix Y) :
    (s.words n).pull (wordPower n A) = wordPower n (s.pull A) :=
  s.words_pull _

variable [DecidableEq X] [DecidableEq Y]

theorem site_pull (i : Fin n) (A : CMatrix Y) :
    (s.words n).pull (atSite i A) = atSite i (s.pull A) := by
  rw [atSite,words_pull,atSite]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h,pull_one]

theorem collective_pull (n : ℕ) (A : CMatrix Y) :
    (s.words n).pull (collectiveOp n A) = collectiveOp n (s.pull A) := by
  simp only [collectiveOp,pull_sum,site_pull]

variable [Fintype Y]

theorem same_site (i : Fin n) (A B : CMatrix Y) :
    (atSite i A)ᴴ * atSite i B = atSite i (Aᴴ * B) := by
  rw [atSite,atSite,atSite,Words.tensor_adjoint,Words.tensor_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

omit [DecidableEq X] in
theorem diff_site {i j : Fin n} (hne : j ≠ i) (A B : CMatrix Y) (hz : s.pull B = 0) :
    (s.words n).pull ((atSite i A)ᴴ * atSite j B) = 0 := by
  rw [atSite,atSite,Words.tensor_adjoint,Words.tensor_mul,words_pull]
  ext x y
  rw [Words.tensor_entry,Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [ite_eq_right hne,ite_true,Matrix.conjTranspose_one,Matrix.one_mul,hz,Matrix.zero_apply]

theorem collective_gram (n : ℕ) (A B : CMatrix Y) (hz : s.pull B = 0) :
    (s.words n).pull ((collectiveOp n A)ᴴ * collectiveOp n B) =
      collectiveOp n (s.pull (Aᴴ * B)) := by
  rw [collectiveOp,collectiveOp,Matrix.conjTranspose_sum,Matrix.sum_mul,pull_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,pull_sum,Finset.sum_eq_single i]
  · rw [same_site,site_pull]
  · exact fun j _ hji => s.diff_site hji A B hz
  · simp

end Shadow

end QuantumSwitch.Accuracy.Optimal.Directional
