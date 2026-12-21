import Accuracy.Optimal.Shared.Signed

/-!
# Keeping one register and moving another to a spectator

For a basis embedding into two registers, the pullback of an observable
on the first register keeps matrix elements precisely when the spectator
labels agree. The dual channel is used on arbitrary input densities.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

structure Shadow (X Y Z : Type) where
  keep : X → Y
  other : X → Z
  unique : ∀ {x y}, keep x = keep y → other x = other y → x = y

namespace Shadow

variable {X Y Z J D : Type} [DecidableEq Z] (s : Shadow X Y Z)

def pull (A : CMatrix Y) : CMatrix X :=
  Matrix.of fun i j => if s.other i = s.other j then A (s.keep i) (s.keep j) else 0

@[simp] theorem pull_entry (A : CMatrix Y) (i j : X) :
    s.pull A i j = if s.other i = s.other j then A (s.keep i) (s.keep j) else 0 := rfl

theorem pull_one [DecidableEq X] [DecidableEq Y] : s.pull 1 = 1 := by
  ext i j
  by_cases h : s.other i = s.other j
  · have he : s.keep i = s.keep j ↔ i = j := ⟨fun hv => s.unique hv h,by rintro rfl; rfl⟩
    simp [Matrix.one_apply,h,he]
  · have hn : i ≠ j := fun e => h (congrArg _ e)
    simp [h,hn]

theorem pull_zero : s.pull 0 = 0 := by
  ext; simp

theorem pull_add (A B : CMatrix Y) : s.pull (A+B) = s.pull A+s.pull B := by
  ext i j
  by_cases h : s.other i = s.other j <;> simp [h]

theorem pull_smul (z : ℂ) (A : CMatrix Y) : s.pull (z • A) = z • s.pull A := by
  ext i j
  by_cases h : s.other i = s.other j <;> simp [h]

theorem pull_sum (I : Finset J) (A : J → CMatrix Y) :
    s.pull (∑ j ∈ I, A j) = ∑ j ∈ I, s.pull (A j) := by
  ext i j
  by_cases h : s.other i = s.other j <;> simp [h,Matrix.sum_apply]

theorem pull_adjoint (A : CMatrix Y) : s.pull Aᴴ = (s.pull A)ᴴ := by
  ext i j
  by_cases h : s.other i = s.other j
  · simp [h]
  · simp [h,Ne.symm h]

theorem pull_positive [Fintype Y] [Fintype Z] {A : CMatrix Y} (h : 0 ≤ A) : 0 ≤ s.pull A := by
  have he : s.pull A = (A ⊗ₖ (1 : CMatrix Z)).submatrix
      (fun i => (s.keep i,s.other i)) (fun i => (s.keep i,s.other i)) := by
    ext i j
    simp [Matrix.one_apply,mul_ite]
  rw [he]
  exact ((h.posSemidef.kronecker Matrix.PosSemidef.one).submatrix _).nonneg

theorem pull_mono [Fintype Y] [Fintype Z] {A B : CMatrix Y} (h : A ≤ B) : s.pull A ≤ s.pull B := by
  have he : s.pull B = s.pull (B-A)+s.pull A := by rw [← pull_add,sub_add_cancel]
  rw [he]
  exact le_add_of_nonneg_left (s.pull_positive (sub_nonneg.mpr h))

def extend (D : Type) : Shadow (X × D) (Y × D) Z where
  keep i := (s.keep i.1,i.2)
  other i := s.other i.1
  unique h h' := Prod.ext (s.unique (congrArg Prod.fst h) h') (congrArg (Prod.snd : Y × D → D) h)

theorem pull_tensor (A : CMatrix Y) (B : CMatrix D) :
    (s.extend D).pull (A ⊗ₖ B) = s.pull A ⊗ₖ B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : s.other i = s.other j <;> simp [extend,h]

variable [DecidableEq Y] [Fintype Y] [Fintype Z]

def slice (z : Z) : Matrix Y X ℂ :=
  Matrix.of fun i j => if s.other j = z then if s.keep j = i then 1 else 0 else 0

theorem slice_pull (A : CMatrix Y) :
    ∑ z, (s.slice z)ᴴ * A * s.slice z = s.pull A := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    slice,Matrix.of_apply,apply_ite star,star_zero,star_one,ite_mul,mul_ite,mul_zero,
    zero_mul,mul_one,one_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,pull_entry]

variable [Fintype X]

def push (ρ : CMatrix X) := ∑ z, s.slice z * ρ * (s.slice z)ᴴ

theorem push_positive {ρ : CMatrix X} (h : 0 ≤ ρ) : 0 ≤ s.push ρ :=
  Finset.sum_nonneg fun _ _ => (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

theorem charge (ρ : CMatrix X) (A : CMatrix Y) :
    Signed.price (s.push ρ) A = Signed.price ρ (s.pull A) := by
  rw [Signed.price,Signed.price,push,← s.slice_pull,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.trace_sum,Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem push_trace [DecidableEq X] (ρ : CMatrix X) : (s.push ρ).trace.re = ρ.trace.re := by
  rw [← Signed.price_one,s.charge,s.pull_one,Signed.price_one]

end Shadow

end QuantumSwitch.Accuracy.Optimal.Directional
