import QuantumSwitch.Stinespring.Port.Retrieval

/-!
# The receiver contraction formula

Fixing an output row and column and the other receiver labels gives an
operator on the input and senders. Its contraction with the corresponding
measurement effect gives the output entry, summed over ports and unused
receiver labels.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell

noncomputable section

variable {n : ℕ} {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  (M : POVM (Fin n) (Sender T n))

def atPort (r : Fin n) (a : Z) (w : Rest Z r) (p : Sender T n) : T × Memory T Z n :=
  (p.1,fill r a w,p.2)

set_option synthInstance.maxSize 1024

private theorem processor_entry (r : Fin n) (a b : Z) (w : Rest Z r) (i j : Sender T n)
    (D : CMatrix (T × Memory T Z n)) :
    (processor M Z * D * (processor M Z)ᴴ) (a,⟨r,w,i⟩) (b,⟨r,w,j⟩) =
      (op M r * D.submatrix (atPort r a w) (atPort r b w) * (op M r)ᴴ) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Matrix.submatrix_apply, processor, Matrix.of_apply,
    apply_ite, star_zero, mul_zero]
  simp [atPort]

theorem retrieve_entry (D : CMatrix (T × Memory T Z n)) (a b : Z) :
    (retrieve M Z).map D a b =
      ∑ r, ∑ w : Rest Z r,
        ((D.submatrix (atPort r a w) (atPort r b w)) * M.effects r).trace := by
  rw [retrieve, ReferenceIsometry.outputChannel_map]
  change (∑ s : Record T Z n,
    (processor M Z * D * (processor M Z)ᴴ) (a,s) (b,s)) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [processor_entry]
  rw [← op_effect, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rfl

end

end QuantumSwitch.Port
