import QuantumSwitch.Haar.Dual.FrameOperator

/-!
# Last-letter recursion of the central Gram element

The coefficient of a permutation is the trace of its wire action.
Closing a moved last leg removes that leg, whereas closing a fixed
last leg contributes the ambient dimension.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def cosets (n : ℕ) : Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1)) where
  toFun p := shift p.1 * fixLast n p.2
  invFun g := (g (Fin.last n), occupied g (Fin.last n))
  left_inv := by
    rintro ⟨r,g⟩
    simp [occupied_mul]
  right_inv g := by simpa using shift_occupied g (Fin.last n)

theorem cosets_leg (r : Fin (n+1)) (g : Perm (Fin n)) :
    leg (wires T (n+1) (cosets n (r,g))) =
      leg (wires T (n+1) (shift r)) * amp T (wires T n g) := by
  change leg (wires T (n+1) (shift r * fixLast n g)) = _
  rw [map_mul, map_mul, leg_fix]
  rfl

theorem cosets_trace (i : Fin n) (g : Perm (Fin n)) :
    (wires T (n+1) (cosets n (i.castSucc,g))).trace = (wires T n g).trace := by
  rw [← leg_trace, cosets_leg]
  exact shift_trace _ _

theorem top_trace (g : Perm (Fin n)) :
    (wires T (n+1) (cosets n (Fin.last n,g))).trace =
      (Fintype.card T : ℂ) * (wires T n g).trace := by
  rw [← leg_trace, cosets_leg, shift_last, map_one, map_one, Matrix.one_mul, amp_trace]

theorem jm_last :
    Young.X (wires T (n+1)) (Fin.last n) =
      ∑ i : Fin n, wires T (n+1) (shift i.castSucc) := by
  have he : univ.erase (Fin.last n) = Iio (Fin.last n) := by
    ext i
    simp only [mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨fun h => lt_of_le_of_ne (Fin.le_last i) h, fun h => h.ne⟩
  rw [Young.X, ← he]
  apply Eq.symm
  refine sum_bij (fun i _ => i.castSucc) (fun i _ => by simp) ?_ ?_ (fun _ _ => rfl)
  · exact fun i _ j _ h => Fin.castSucc_injective _ h
  · intro i hi
    induction i using Fin.lastCases with
    | last => simp at hi
    | cast i => exact ⟨i,mem_univ _,rfl⟩

def offset (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (d : ℕ) :
    CMatrix (Words (n+1) T) :=
  (d : ℂ) • (1 : CMatrix _) + Young.X (wires T (n+1)) (Fin.last n)

theorem cycle_step :
    leg (cycle T (n+1)) =
      leg (offset T n (Fintype.card T)) * amp T (cycle T n) := by
  rw [cycle, ← Equiv.sum_comp (cosets n), Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    map_add, add_comm]
  conv_rhs =>
    rw [offset, jm_last, map_add, map_smul, map_one, map_sum, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.sum_mul, add_comm]
  rw [add_comm]
  congr 1
  · rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_sum, map_smul, cosets_trace, cosets_leg, cycle, Matrix.mul_sum,
      Matrix.mul_smul]
  · simp only [map_sum, map_smul, top_trace, cosets_leg, shift_last, map_one, Matrix.one_mul,
      cycle, Finset.smul_sum, smul_smul]

end QuantumSwitch.Haar.Dual
