import QuantumSwitch.Stinespring.Port.Pick
import QIT.Core.Measurement

/-!
# Realizing deterministic port retrieval

The receiver words precede the sender words in the program memory. The
measurement acts on the input and senders. The announced receiver is
returned and all remaining receivers, together with the full measurement
record, are discarded.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

set_option synthInstance.maxSize 1024

abbrev Sender (T : Type) (n : ℕ) := T × Words n T
abbrev Memory (T Z : Type) (n : ℕ) := Words n Z × Words n T
abbrev Record (T Z : Type) (n : ℕ) := Σ r : Fin n, Rest Z r × Sender T n

variable {n : ℕ} {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (M : POVM (Fin n) (Sender T n))

def op (r : Fin n) : CMatrix (Sender T n) :=
  (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.pos r).nonneg).choose

theorem op_effect (r : Fin n) : (op M r)ᴴ * op M r = M.effects r :=
  (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.pos r).nonneg).choose_spec.symm

def processor (Z : Type) [DecidableEq Z] : Matrix (Z × Record T Z n) (T × Memory T Z n) ℂ :=
  Matrix.of fun p a =>
    if a.2.1 = fill p.2.1 p.1 p.2.2.1
    then op M p.2.1 p.2.2.2 (a.1,a.2.2) else 0

omit [Fintype Z] in
theorem branch_sum (r : Fin n) (x y : T) (p q : Words n T) (u v : Words n Z)
    (w : Rest Z r) (a b : Z) :
    (∑ i, processor M Z (a,⟨r,w,i⟩) (x,u,p) *
      star (processor M Z (b,⟨r,w,i⟩) (y,v,q))) =
        if u = fill r a w ∧ v = fill r b w then M.effects r (y,q) (x,p) else 0 := by
  by_cases hu : u = fill r a w <;> by_cases hv : v = fill r b w <;>
    simp [processor, hu, hv]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    using! congrFun (congrFun (op_effect M r) (y,q)) (x,p)

theorem branch_total (r : Fin n) (x y : T) (p q : Words n T) (u v : Words n Z) :
    (∑ a : Z, ∑ w : Rest Z r, ∑ i, processor M Z (a,⟨r,w,i⟩) (x,u,p) *
      star (processor M Z (a,⟨r,w,i⟩) (y,v,q))) =
      if u = v then M.effects r (y,q) (x,p) else 0 := by
  simp_rw [branch_sum]
  have h := Equiv.sum_comp (pick Z r).symm
    (fun t => if u = t ∧ v = t then M.effects r (y,q) (x,p) else 0)
  rw [Fintype.sum_prod_type] at h
  exact h.trans (by
    rw [Finset.sum_eq_single u]
    · simp [eq_comm]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp)

set_option maxHeartbeats 600000 in
theorem processor_iso (Z : Type) [Fintype Z] [DecidableEq Z] :
    (processor M Z)ᴴ * processor M Z = 1 := by
  ext ⟨y,v,q⟩ ⟨x,u,p⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have h (r : Fin n) :
      (∑ a : Z, ∑ w : Rest Z r, ∑ i, star (processor M Z (a,⟨r,w,i⟩) (y,v,q)) *
        processor M Z (a,⟨r,w,i⟩) (x,u,p)) =
        if u = v then M.effects r (y,q) (x,p) else 0 := by
    simpa only [mul_comm] using branch_total M r x y p q u v
  simp only [Fintype.sum_prod_type] at h
  simp_rw [h]
  by_cases huv : u = v
  · subst v
    simp only [ite_true, ← Matrix.sum_apply, M.sum_eq_one, Matrix.one_apply, Prod.mk.injEq,
      true_and]
  · simp [huv, Ne.symm huv]

def retrieve (Z : Type) [Fintype Z] [DecidableEq Z] : Channel (T × Memory T Z n) Z :=
  (⟨processor M Z, processor_iso M Z⟩ :
    ReferenceIsometry (T × Memory T Z n) (Z × Record T Z n)).outputChannel

theorem retrieve_single (x y : T) (p q : Words n T) (u v : Words n Z) :
    (retrieve M Z).map (Matrix.single (x,u,p) (y,v,q) 1) =
      ∑ r, M.effects r (y,q) (x,p) • (select Z r).map (Matrix.single u v 1) := by
  ext a b
  rw [retrieve, outputChannel_slices, Words.kraus_entry, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, select_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∑ i, processor M Z (a,⟨r,w,i⟩) (x,u,p) *
      star (processor M Z (b,⟨r,w,i⟩) (y,v,q))) = _
  rw [branch_sum, Matrix.single_apply, mul_ite, mul_one, mul_zero]

end

end QuantumSwitch.Port
