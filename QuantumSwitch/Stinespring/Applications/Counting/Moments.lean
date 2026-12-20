import QuantumSwitch.Channels.WireMaps

/-!
# Repeated zero outcomes with fresh detector registers

A forward or reverse call starts with a new detector in the same basis
state. Conditioning on its return to zero gives the appropriate matrix
element of the coupling or of its adjoint. We retain unnormalized states,
whose traces are the probabilities of the histories.
-/

namespace QuantumSwitch.Counting

open QIT Matrix Wires

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

def select (U : CMatrix (T × E)) (z : E) (X : CMatrix T) : CMatrix T :=
  block (U * Matrix.kronecker X (Matrix.single z z 1) * Uᴴ) z z

def effect (U : CMatrix (T × E)) (z : E) := (block U z z)ᴴ * block U z z

omit [DecidableEq T] in
theorem select_eq (U : CMatrix (T × E)) (z : E) (X : CMatrix T) :
    select U z X = block U z z * X * (block U z z)ᴴ := by
  ext i j
  simp [select, block, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.single_apply, ite_and,
    Finset.sum_ite_irrel, ite_mul, mul_ite]

omit [DecidableEq T] in
theorem select_trace (U : CMatrix (T × E)) (z : E) (X : CMatrix T) :
    (select U z X).trace = (X * effect U z).trace := by
  rw [select_eq, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, effect]

omit [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] in
theorem block_adjoint (U : CMatrix (T × E)) (z : E) : block Uᴴ z z = (block U z z)ᴴ := rfl

omit [DecidableEq T] in
theorem pair (U : CMatrix (T × E)) (z : E) (X : CMatrix T) :
    select Uᴴ z (select U z X) = effect U z * X * effect U z := by
  rw [select_eq, select_eq, block_adjoint, Matrix.conjTranspose_conjTranspose, effect]
  simp only [Matrix.mul_assoc]

def history (U : CMatrix (T × E)) (z : E) (X : CMatrix T) : ℕ → CMatrix T
  | 0 => X
  | n+1 => select Uᴴ z (select U z (history U z X n))

theorem history_eq (U : CMatrix (T × E)) (z : E) (X : CMatrix T) (ℓ : ℕ) :
    history U z X ℓ = effect U z ^ ℓ * X * effect U z ^ ℓ := by
  induction ℓ with
  | zero => simp [history]
  | succ ℓ ih =>
    rw [history, pair, ih]
    conv_rhs =>
      lhs
      lhs
      rw [pow_succ']
    rw [pow_succ]
    simp only [Matrix.mul_assoc]

theorem zero_moment (U : Matrix.unitaryGroup (T × E) ℂ) (z : E) (ρ : State T) (ℓ : ℕ) :
    (history U.val z ρ.matrix ℓ).trace =
      (ρ.matrix * effect U.val z ^ (2*ℓ)).trace := by
  rw [history_eq, Matrix.trace_mul_cycle, ← pow_add, ← two_mul, Matrix.trace_mul_comm]

end

end QuantumSwitch.Counting
