import Accuracy.Optimal.Moderate.Pieces

/-! # Summing a marked tensor factor over all successful positions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Young Shared Equiv Lower Lower.Frame
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} {T D : Type}
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

def localUnit (i : Fin n) (M : CMatrix T) : CMatrix (Words n T) :=
  Words.tensor (fun t => if t = i then M else 1)

def allUnits (n : ℕ) (M : CMatrix T) : CMatrix (Words n T) :=
  ∑ i : Fin n, localUnit i M

omit [DecidableEq T] [DecidableEq D] in
theorem effect_sum (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D) :
    ∑ e, effect A B M e = Aᴴ * M * A + Bᴴ * B := by
  rw [Fintype.sum_option]
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,effect,Matrix.of_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rfl

omit [DecidableEq T] [DecidableEq D] in
theorem independent_tensor (F : Fin n → Option T → CMatrix T) :
    (∑ w : Words n (Option T), Words.tensor (fun t => F t (w t))) =
      Words.tensor (fun t => ∑ e, F t e) := by
  ext x y
  simp only [Matrix.sum_apply,Words.tensor_entry]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Option T)
    (fun t e => F t e (x t) (y t))).symm

theorem piece_sum {A : Matrix D T ℂ} {B : CMatrix T} (h : Aᴴ * A + Bᴴ * B = 1) :
    (∑ w : Words n (Option T), (piece A B w)ᴴ * piece A B w) = 1 := by
  have he (w : Words n (Option T)) : (piece A B w)ᴴ * piece A B w =
      Words.tensor (fun t => effect A B 1 (w t)) := by
    have hh := piece_pullback A B w (fun _ => 1)
    simp only [Function.comp_def,Words.tensor_one, Matrix.mul_one] at hh
    exact hh
  simp_rw [he]
  rw [independent_tensor (fun _ : Fin n => effect A B 1),effect_sum,Matrix.mul_one,h,
    Words.tensor_one]

def retained (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D)
    (i t : Fin n) (e : Option T) : CMatrix T :=
  if t = i then if e = none then Aᴴ * M * A else 0
  else effect A B 1 e

omit [Fintype T] [DecidableEq T] in
theorem retained_inside (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D)
    (w : Words n (Option T)) (i : Fin (chosen w).card) :
    (piece A B w)ᴴ * localUnit i M * piece A B w =
      Words.tensor (fun t => retained A B M (inside (chosen w) i) t (w t)) := by
  let a := inside (chosen w) i
  let U : Fin n → CMatrix D := fun t => if t = a then M else 1
  have hu : localUnit i M = Words.tensor (U ∘ inside (chosen w)) := by
    simp [localUnit,U,a,Function.comp_def]
  rw [hu,piece_pullback]
  congr 1
  funext t
  by_cases ht : t = a
  · subst t
    have hj : w a = none := (mem_chosen w _).mp (inside_mem _ _)
    simp only [U,retained,show inside (chosen w) i = a from rfl,hj,ite_true,effect]
  · simp only [U,retained,show inside (chosen w) i = a from rfl,ite_eq_right ht]

omit [Fintype T] [DecidableEq T] in
theorem retained_outside (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D)
    (w : Words n (Option T)) (i : Fin n) (hi : i ∉ chosen w) :
    Words.tensor (fun t => retained A B M i t (w t)) = 0 := by
  ext x y
  rw [Words.tensor_entry,Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [retained,mt (mem_chosen w i).mpr hi])

omit [Fintype T] [DecidableEq T] in
theorem retained_sum (A : Matrix D T ℂ) (B : CMatrix T) (M : CMatrix D)
    (w : Words n (Option T)) :
    (piece A B w)ᴴ * allUnits (chosen w).card M * piece A B w =
      ∑ i : Fin n, Words.tensor (fun t => retained A B M i t (w t)) := by
  let f := fun i : Fin n => Words.tensor (fun t => retained A B M i t (w t))
  rw [allUnits,Matrix.mul_sum,Matrix.sum_mul]
  refine (Finset.sum_congr rfl (fun i _ => retained_inside A B M w i)).trans ?_
  rw [sum_inside (chosen w) f]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ => retained_outside A B M w i)

theorem piece_sum_units {A : Matrix D T ℂ} {B : CMatrix T} (h : Aᴴ * A + Bᴴ * B = 1)
    (M : CMatrix D) :
    (∑ w : Words n (Option T), (piece A B w)ᴴ * allUnits (chosen w).card M * piece A B w) =
      allUnits n (Aᴴ * M * A) := by
  simp_rw [retained_sum]
  rw [Finset.sum_comm,allUnits]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [independent_tensor (retained A B M i),localUnit]
  congr 1
  funext t
  by_cases ht : t = i
  · simp [retained,ht]
  · simp only [retained,ite_eq_right ht,effect_sum,Matrix.mul_one,h]

end QuantumSwitch.Accuracy.Optimal.Moderate
