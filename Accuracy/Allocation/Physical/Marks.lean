import Accuracy.Allocation.Physical.Tape

/-! # One marked record on a word, and concatenation at the cut -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix Score QIT
open scoped Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {m r u : ℕ}

def marks (m : ℕ) (Z : CMatrix A) : CMatrix (Words m A) :=
  ∑ i : Fin m, site 1 Z i

omit [Fintype A] in
theorem mark_first (Z : CMatrix A) (a b : A) (w v : Words m A) :
    site 1 Z 0 (prepend a w) (prepend b v) = Z a b * (1 : CMatrix (Words m A)) w v := by
  rw [site,Words.tensor_entry,Fin.prod_univ_succ,← power_one, power_entry]
  simp
  left
  exact Finset.prod_congr rfl fun i _ => congrArg₂ (fun x y => (1 : CMatrix A) x y)
    (prepend_succ a w i) (prepend_succ b v i)

omit [Fintype A] in
theorem mark_next (Z : CMatrix A) (a b : A) (w v : Words m A) (i : Fin m) :
    site 1 Z i.succ (prepend a w) (prepend b v) =
      (1 : CMatrix A) a b * site 1 Z i w v := by
  rw [site,Words.tensor_entry,Fin.prod_univ_succ,site,Words.tensor_entry]
  simp [Ne.symm (Fin.succ_ne_zero i)]
  exact Or.inl (congrArg₂ (fun x y => (1 : CMatrix A) x y)
    (prepend_zero a w) (prepend_zero b v))

omit [Fintype A] in
theorem marks_prepend (Z : CMatrix A) (a b : A) (w v : Words m A) :
    marks (m+1) Z (prepend a w) (prepend b v) =
      Z a b * (1 : CMatrix (Words m A)) w v + (1 : CMatrix A) a b * marks m Z w v := by
  rw [marks,Matrix.sum_apply,Fin.sum_univ_succ,mark_first]
  simp only [mark_next, marks, Matrix.sum_apply,Finset.mul_sum]

def join (x : Words r A) (y : Words u A) : Words (r+u) A := Fin.append x y

omit [Fintype A] [DecidableEq A] in
@[simp] theorem join_fst (x : Words r A) (y : Words u A) :
    fstWord r u (join x y) = x := by funext i; simp [fstWord,join]

omit [Fintype A] [DecidableEq A] in
@[simp] theorem join_snd (x : Words r A) (y : Words u A) :
    sndWord r u (join x y) = y := by funext i; simp [sndWord,join]

omit [Fintype A] [DecidableEq A] in
@[simp] theorem join_words (x : Words (r+u) A) :
    join (fstWord r u x) (sndWord r u x) = x := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join,fstWord,sndWord]

def joinEquiv (r u : ℕ) (A : Type) : Words r A × Words u A ≃ Words (r+u) A where
  toFun p := join p.1 p.2
  invFun w := (fstWord r u w,sndWord r u w)
  left_inv := by intro p; simp
  right_inv := join_words

omit [DecidableEq A] in
theorem sum_join {R : Type} [AddCommMonoid R] (f : Words (r+u) A → R) :
    (∑ w, f w) = ∑ x : Words r A, ∑ y : Words u A, f (join x y) := by
  rw [← (joinEquiv r u A).sum_comp f,Fintype.sum_prod_type]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem power_join (Z : CMatrix A) (x x' : Words r A) (y y' : Words u A) :
    power (r+u) Z (join x y) (join x' y') = power r Z x x' * power u Z y y' := by
  simp only [power_entry,Fin.prod_univ_add,join,Fin.append_left,Fin.append_right]

omit [Fintype A] in
theorem site_join (Z : CMatrix A) (x x' : Words r A) (y y' : Words u A) (i : Fin u) :
    site 1 Z (Fin.natAdd r i) (join x y) (join x' y') =
      (1 : CMatrix (Words r A)) x x' * site 1 Z i y y' := by
  have hn (j : Fin r) : Fin.castAdd u j ≠ Fin.natAdd r i := by
    intro h
    have he := congrArg Fin.val h
    simp at he
    omega
  rw [site,Words.tensor_entry,Fin.prod_univ_add,← power_one, power_entry,
    site,Words.tensor_entry]
  simp [join,hn]
  left
  exact Finset.prod_congr rfl fun j _ => congrArg₂ (fun a b => (1 : CMatrix A) a b)
    (congrFun (join_fst x y) j) (congrFun (join_fst x' y') j)

end QuantumSwitch.Accuracy.Allocation.Physical
