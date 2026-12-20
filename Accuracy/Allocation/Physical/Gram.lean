import Accuracy.Allocation.Physical.Marks

/-! # Contraction against a suffix, with and without a marked record -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped Kronecker

variable {E : Type} [Fintype E] {X Y D : Register}

def sandwich (K : E → Matrix Y X ℂ) (F : CMatrix E) (V : CMatrix Y) : CMatrix X :=
  ∑ a, ∑ b, F a b • ((K a)ᴴ * V * K b)

theorem sandwich_identity [DecidableEq E] (K : E → Matrix Y X ℂ) (V : CMatrix Y) :
    sandwich (Y := Y) (X := X) K 1 V = ∑ a, (K a)ᴴ * V * K a := by
  simp [sandwich,Matrix.one_apply,ite_smul]

theorem sandwich_zero (K : E → Matrix Y X ℂ) (A : CMatrix E) :
    sandwich (Y := Y) (X := X) K A 0 = 0 := by simp [sandwich]

theorem sandwich_sum {F : Type} [Fintype F] (K : E → Matrix Y X ℂ) (A : CMatrix E)
    (V : F → CMatrix Y) : sandwich (Y := Y) (X := X) K A (∑ i, V i) =
      ∑ i, sandwich (Y := Y) (X := X) K A (V i) := by
  simp only [sandwich,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  conv => lhs; arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

namespace Tape

variable {I : Type} [Fintype I] [DecidableEq I] {T R : Register}

def gram (P : Tape I X Y) (U : CMatrix (Letter I)) :=
  ∑ w, (P.amp U 1 1 w)ᴴ * P.amp U 1 1 w

def loss (P : Tape I X Y) (U A : CMatrix (Letter I)) :=
  ∑ w, ∑ v, marks P.m A w v • ((P.amp U 1 1 w)ᴴ * P.amp U 1 1 v)

omit [DecidableEq I] in
theorem gram_pure (V : Matrix Y X ℂ) (U : CMatrix (Letter I)) :
    (pure V : Tape I X Y).gram U = Vᴴ * V := by
  simp only [gram,amp_pure]
  change (∑ _ : Words 0 (Letter I), Vᴴ * V) = _
  simp

theorem loss_pure (V : Matrix Y X ℂ) (U A : CMatrix (Letter I)) :
    (pure V : Tape I X Y).loss U A = 0 := by simp [loss,pure,marks]

omit [DecidableEq I] in
theorem gram_pre (P : Tape I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (U : CMatrix (Letter I)) :
    (P.pre K n).gram U = Kᴴ * P.gram U * K := by
  rw [gram,gram,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [amp_pre]
  simp [Matrix.mul_assoc]

theorem loss_pre (P : Tape I D Y) (K : Matrix D X ℂ) (n : ℕ)
    (U A : CMatrix (Letter I)) :
    (P.pre K n).loss U A = Kᴴ * P.loss U A * K := by
  simp only [loss,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [amp_pre,amp_pre]
  simp [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

def headOp (R : Register) (C : Layout I T) (p : ℝ) (U : CMatrix (Letter I))
    (a : Letter I) : CMatrix (T × R) := emit C p U a ⊗ₖ (1 : CMatrix R)

omit [DecidableEq I] in
theorem amp_burst_one (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (U : CMatrix (Letter I)) (a : Letter I) (w : P.letters) :
    (P.burst C p).amp U 1 1 (prepend a w) =
      P.amp U 1 1 w * headOp R C p U a := by rw [amp_burst]; simp [headOp]

theorem gram_burst (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (U : CMatrix (Letter I)) :
    (P.burst C p).gram U =
      sandwich (Y := T.tensor R) (X := T.tensor R) (headOp R C p U) 1 (P.gram U) := by
  rw [gram,sandwich_identity]
  change (∑ w : Words (P.m+1) (Letter I), _) = _
  rw [sum_prepend]
  simp only [gram,amp_burst_one,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_assoc]

theorem loss_burst (P : Tape I (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (U A : CMatrix (Letter I)) :
    (P.burst C p).loss U A =
      sandwich (Y := T.tensor R) (X := T.tensor R) (headOp R C p U) A (P.gram U) +
      sandwich (Y := T.tensor R) (X := T.tensor R) (headOp R C p U) 1 (P.loss U A) := by
  simp only [loss]
  change (∑ w : Words (P.m+1) (Letter I), ∑ v : Words (P.m+1) (Letter I),
    marks (P.m+1) A w v • (((P.burst C p).amp U 1 1 w)ᴴ * (P.burst C p).amp U 1 1 v)) = _
  rw [sum_prepend]
  conv => lhs; arg 2; ext a; arg 2; ext w; rw [sum_prepend]
  simp only [marks_prepend,amp_burst_one,add_smul,Finset.sum_add_distrib]
  congr 1
  · simp only [sandwich,gram,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum,
      Matrix.one_apply,mul_ite,mul_zero,ite_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Matrix.conjTranspose_mul,Matrix.mul_assoc,mul_one]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [sandwich_identity]
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,ite_smul,zero_smul,
      Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    simp

end Tape
end QuantumSwitch.Accuracy.Allocation.Physical
