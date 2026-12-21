import Accuracy.Optimal.Precision.Setting

/-!
# Resolving a helper by its actual group and coordinate

A primary test retains its group coherently. A helper first separates
the group, then offers just one of the two coordinates for submission.
The other coordinate is an untouched spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker

def keepRaw (A : CMatrix (Record k)) : Matrix (Record k) (Raw k) ℂ :=
  Matrix.of fun i j => Sum.elim (fun r => A i r) (fun _ => 0) j

def readGroup (k : ℕ) (c : Bit) : Matrix (Pair k) (Record k) ℂ :=
  Matrix.of fun i j => if j = (c,i) then 1 else 0

def order (k : ℕ) (b : Bit) : Pair k ≃ Pair k :=
  if b = 0 then Equiv.prodComm _ _ else Equiv.refl _

def choosePair (c b : Bit) (A : CMatrix (Record k)) : Matrix (Pair k) (Raw k) ℂ :=
  Iso.perm (readGroup k c * keepRaw A) (order k b) (Equiv.refl _)

theorem keepRaw_apply (A : CMatrix (Record k)) (i : Record k) (j : Raw k) :
    keepRaw A i j = Sum.elim (fun r => A i r) (fun _ => 0) j := rfl

theorem keepRaw_back (A B : CMatrix (Record k)) :
    Iso.back (keepRaw A) B =
      Matrix.fromBlocks (Iso.back A B) 0 0 (0 : CMatrix Unit) := by
  ext (i|i) (j|j) <;> simp [Iso.back,Matrix.mul_apply,keepRaw]

theorem keepRaw_gram {I : Type} [Fintype I] (A : I → CMatrix (Record k)) (i : I) :
    (keepRaw (A i))ᴴ * keepRaw (A i) = (branch A (some i))ᴴ * branch A (some i) := by
  ext (a|a) (b|b) <;>
    simp [keepRaw,branch,complete,Matrix.mul_apply,Fintype.sum_sum_type]

theorem keepRaw_complete {I : Type} [Fintype I] (A : I → CMatrix (Record k))
    (h : ∑ i, (branch A i)ᴴ * branch A i = 1) :
    (branch A none)ᴴ * branch A none + ∑ i, (keepRaw (A i))ᴴ * keepRaw (A i) = 1 := by
  rw [Fintype.sum_option] at h
  simpa only [keepRaw_gram] using h

theorem readGroup_entry (A : Matrix (Record k) (Raw k) ℂ) (c : Bit)
    (x : Pair k) (i : Raw k) : (readGroup k c * A) x i = A (c,x) i := by
  simp [Matrix.mul_apply,readGroup,ite_mul]

theorem readGroup_pull (c d : Bit) (A : CMatrix (Pair k)) :
    (readGroup k c)ᴴ * A * readGroup k d = move c d A := by
  ext ⟨e,x⟩ ⟨f,y⟩
  simp [readGroup,move,Matrix.mul_apply,ite_and,apply_ite star,ite_mul,mul_ite,
    Finset.sum_ite_irrel]
  split_ifs <;> rfl

theorem sum_diagonal_moves (D : Bit → CMatrix (Pair k)) :
    ∑ c, move c c (D c) = groups D := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.sum_apply,move,groups,ite_and,eq_comm]

theorem groups_id (k : ℕ) : groups (fun _ => (1 : CMatrix (Pair k))) = 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [groups,Matrix.one_apply,ite_and]

theorem choose_gram (b : Bit) (A : CMatrix (Record k)) :
    ∑ c, (choosePair c b A)ᴴ * choosePair c b A = (keepRaw A)ᴴ * keepRaw A := by
  have h (c : Bit) : (choosePair c b A)ᴴ * choosePair c b A =
      (keepRaw A)ᴴ * move c c 1 * keepRaw A := by
    rw [choosePair,Iso.perm_gram,← readGroup_pull,Matrix.mul_one]
    change (readGroup k c * keepRaw A)ᴴ * (readGroup k c * keepRaw A) = _
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [sum_diagonal_moves (fun _ => (1 : CMatrix (Pair k))),groups_id,Matrix.mul_one]

def factorOn (b : Bit) (P : CMatrix (Fin k)) : CMatrix (Pair k) :=
  if b = 0 then P ⊗ₖ (1 : CMatrix (Fin k)) else (1 : CMatrix (Fin k)) ⊗ₖ P

theorem order_factor (b : Bit) (P : CMatrix (Fin k)) :
    Iso.perm (factorOn b P) (order k b) (order k b) =
      (1 : CMatrix (Fin k)) ⊗ₖ P := by
  by_cases h : b = 0
  · ext ⟨x,z⟩ ⟨y,w⟩
    simp [order,factorOn,Iso.perm,h,mul_comm]
    exact Or.inl rfl
  · rw [order,factorOn,ite_eq_right h,ite_eq_right h]
    rfl

theorem choose_back (b c : Bit) (A : CMatrix (Record k)) (P : CMatrix (Fin k)) :
    Iso.back (choosePair c b A) ((1 : CMatrix (Fin k)) ⊗ₖ P) =
      Iso.back (keepRaw A) (move c c (factorOn b P)) := by
  rw [choosePair,← order_factor b P,Iso.back_perm,Iso.back_comp,
    show Iso.back (readGroup k c) (factorOn b P) = move c c (factorOn b P) from readGroup_pull _ _ _]
  rfl

end QuantumSwitch.Accuracy.Optimal.Precision
