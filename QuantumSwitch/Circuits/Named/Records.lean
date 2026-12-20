import QuantumSwitch.Circuits.Memory

/-!
# Keeping the private instrument outcome across a query

A direct sum carries the outcome and the original quantum memory. Reading
the outcome after a query commutes with every linear filling of that slot.
Normalization applies to every input of the larger memory, including
off-diagonal entries between distinct outcomes.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Named

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (T : Register) (R : ι → Register)

abbrev store := Register.of (Σ i, (R i).basis)

def row (i : ι) : Matrix (T × R i) (T × store R) ℂ :=
  Matrix.of fun a b => if (a.1, (⟨i,a.2⟩ : store R)) = b then 1 else 0

theorem row_apply (i : ι) (a : T × R i) (b : T × store R) :
    row T R i a b = if (a.1, (⟨i,a.2⟩ : store R)) = b then 1 else 0 := rfl

theorem row_self (i : ι) : row T R i * (row T R i)ᴴ = 1 := by
  ext ⟨x,r⟩ ⟨y,t⟩
  simp [Matrix.mul_apply, row_apply, Matrix.one_apply, eq_comm]

theorem row_cross {i j : ι} (h : i ≠ j) : row T R i * (row T R j)ᴴ = 0 := by
  ext ⟨x,r⟩ ⟨y,t⟩
  simp [Matrix.mul_apply, row_apply, h]

def write (i : ι) : MatrixMap (T × R i) (T × store R) :=
  MatrixMap.ofKraus (fun _ : Unit => (row T R i)ᴴ)

def read (i : ι) : MatrixMap (T × store R) (T × R i) :=
  MatrixMap.ofKraus (fun _ : Unit => row T R i)

theorem write_cp (i : ι) : MatrixMap.IsCompletelyPositive (write T R i) :=
  MatrixMap.ofKraus_completelyPositive _

theorem read_cp (i : ι) : MatrixMap.IsCompletelyPositive (read T R i) :=
  MatrixMap.ofKraus_completelyPositive _

theorem write_apply (i : ι) (ρ : CMatrix (T × R i)) :
    write T R i ρ = (row T R i)ᴴ * ρ * row T R i := by
  simp [write, MatrixMap.ofKraus]

theorem write_tp (i : ι) : MatrixMap.IsTracePreserving (write T R i) := by
  intro ρ
  rw [write_apply, Matrix.trace_mul_cycle, row_self, Matrix.one_mul]

theorem read_apply (i : ι) (ρ : CMatrix (T × store R)) :
    read T R i ρ = row T R i * ρ * (row T R i)ᴴ := by
  simp [read, MatrixMap.ofKraus]

theorem read_entry (i : ι) (ρ : CMatrix (T × store R)) (a b : T × R i) :
    read T R i ρ a b = ρ (a.1,⟨i,a.2⟩) (b.1,⟨i,b.2⟩) := by
  rw [read_apply]
  simp [Matrix.mul_apply, row_apply]

theorem read_self (i : ι) (ρ : CMatrix (T × R i)) :
    read T R i (write T R i ρ) = ρ := by
  rw [read_apply, write_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, row_self,
    Matrix.one_mul, Matrix.mul_assoc, row_self, Matrix.mul_one]

theorem read_cross {i j : ι} (h : i ≠ j) (ρ : CMatrix (T × R j)) :
    read T R i (write T R j ρ) = 0 := by
  rw [read_apply, write_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, row_cross T R h,
    Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

def retrieve : Instrument (T.tensor (store R)) (fun i => T.tensor (R i)) where
  op := read T R
  cp := read_cp T R
  total := by
    intro ρ
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun u _ => ?_
    exact read_entry T R i ρ (x,u) (x,u)

theorem read_sum (i : ι) (ρ : ∀ j, CMatrix (T × R j)) :
    read T R i (∑ j, write T R j (ρ j)) = ρ i := by
  rw [map_sum, Finset.sum_eq_single i, read_self]
  · exact fun j _ hj => read_cross T R (Ne.symm hj) _
  · simp

theorem read_extend (U : Register) (i : ι) (F : MatrixMap T U)
    (ρ : CMatrix (T × store R)) :
    read U R i (Circuit.extend (store R) F ρ) =
      Circuit.extend (R i) F (read T R i ρ) := by
  ext ⟨x,r⟩ ⟨y,t⟩
  rw [read_entry, Circuit.extend_apply, Circuit.extend_apply]
  have h : Circuit.cut (read T R i ρ) r t = Circuit.cut ρ ⟨i,r⟩ ⟨i,t⟩ := by
    ext a b
    exact read_entry T R i ρ (a,r) (b,t)
  rw [h]

end QuantumSwitch.Named
