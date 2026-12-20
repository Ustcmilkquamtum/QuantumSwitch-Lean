import QuantumSwitch.Stinespring.Port.Contraction

/-!
# The Choi operator of deterministic port teleportation

A normalized resource coefficient matrix C gives the pure vector with
amplitude C(p,r) on receiver word r and sender word p. The input-first
Choi matrix is the transpose of a sum of partially traced effects,
sandwiched by I ⊗ C.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires Young.Bell
open scoped Kronecker

noncomputable section

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def resource (C : CMatrix (Words n T)) (h : (Cᴴ * C).trace = 1) :
    PureVector (Memory T T n) where
  amp p := C p.2 p.1
  trace_rankOne_eq_one := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      rankOneMatrix_apply, mul_comm] using h

def lift (C : CMatrix (Words n T)) : CMatrix (Sender T n) := (1 : CMatrix T) ⊗ₖ C

def weighted (C : CMatrix (Words n T)) (B : CMatrix (Sender T n)) : CMatrix (Sender T n) :=
  (lift C)ᴴ * B * lift C

def reduce (r : Fin n) (B : CMatrix (Sender T n)) : CMatrix (T × T) :=
  Matrix.of fun p q => ∑ w : Rest T r, B (p.1,fill r p.2 w) (q.1,fill r q.2 w)

private theorem single_sandwich {I : Type} [Fintype I] [DecidableEq I] (C : CMatrix I)
    (a b i j : I) : (C * Matrix.single a b (1 : ℂ) * Cᴴ) i j = C i a * star (C j b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

theorem resource_slice (C : CMatrix (Words n T)) (h : (Cᴴ * C).trace = 1)
    (x y a b : T) (r : Fin n) (w : Rest T r) :
    (Matrix.kronecker (Matrix.single x y 1) (resource C h).state.matrix).submatrix
      (atPort r a w) (atPort r b w) =
        lift C * Matrix.single (x,fill r a w) (y,fill r b w) 1 * (lift C)ᴴ := by
  ext ⟨i,p⟩ ⟨j,q⟩
  rw [single_sandwich]
  by_cases hi : x = i <;> by_cases hj : y = j <;>
    simp [Matrix.kronecker, atPort, lift, Matrix.single, hi, hj,
      eq_comm, resource]

theorem choi_decode (M : POVM (Fin n) (Sender T n)) (C : CMatrix (Words n T))
    (h : (Cᴴ * C).trace = 1) :
    MatrixMap.choi (Program.decode (retrieve M T) (resource C h).state).map =
      (∑ r, reduce r (weighted C (M.effects r)))ᵀ := by
  ext ⟨x,a⟩ ⟨y,b⟩
  change (Program.decode (retrieve M T) (resource C h).state).map
    (Matrix.single x y 1) a b = (∑ r, reduce r (weighted C (M.effects r))) (y,b) (x,a)
  rw [Program.decode_map, retrieve_entry, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [reduce, Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [resource_slice, Matrix.mul_assoc _ (lift C)ᴴ, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.trace_mul_single]
  simp [weighted]

end

end QuantumSwitch.Port
