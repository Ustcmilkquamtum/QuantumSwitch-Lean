import Accuracy.TwoSidedCorrection.Arm

/-!
# Coherent control with unequal arm memories

We store the control in the summand label while a query is in flight.
Each query tensor is an ordinary query times an identity on the entire
sum. The output control is restored without measuring the label.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing.Arm

open Matrix QIT Finset
open scoped Kronecker

noncomputable section

variable {X Y Q Z O M N M' N' : Type}

def start (P : Matrix (Q × M) X ℂ) (R : Matrix (Q × M') X ℂ) :
    Matrix (Q × (M ⊕ M')) (Fin 2 × X) ℂ :=
  Matrix.of fun u v => match u.2 with
  | Sum.inl m => if v.1 = 0 then P (u.1,m) v.2 else 0
  | Sum.inr m => if v.1 = 1 then R (u.1,m) v.2 else 0

def finish (P : Matrix Y (O × N) ℂ) (R : Matrix Y (O × N') ℂ) :=
  (start Pᴴ Rᴴ)ᴴ

def move (P : Matrix (Z × N) (Q × M) ℂ) (R : Matrix (Z × N') (Q × M') ℂ) :
    Matrix (Z × (N ⊕ N')) (Q × (M ⊕ M')) ℂ :=
  Matrix.of fun u v => match u.2, v.2 with
  | Sum.inl n, Sum.inl m => P (u.1,n) (v.1,m)
  | Sum.inr n, Sum.inr m => R (u.1,n) (v.1,m)
  | _, _ => 0

theorem move_adj (P : Matrix (Z × N) (Q × M) ℂ) (R : Matrix (Z × N') (Q × M') ℂ) :
    (move P R)ᴴ = move Pᴴ Rᴴ := by
  ext ⟨q,m⟩ ⟨z,n⟩
  cases m <;> cases n <;> simp [move]

theorem move_mul [Fintype Z] [Fintype N] [Fintype N']
    {S S' : Type} (A : Matrix (O × S) (Z × N) ℂ) (B : Matrix (O × S') (Z × N') ℂ)
    (P : Matrix (Z × N) (Q × M) ℂ) (R : Matrix (Z × N') (Q × M') ℂ) :
    move A B * move P R = move (A * P) (B * R) := by
  ext ⟨o,s⟩ ⟨q,m⟩
  cases s <;> cases m <;>
    simp [move, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem move_start [Fintype Q] [Fintype M] [Fintype M']
    (A : Matrix (Z × N) (Q × M) ℂ) (B : Matrix (Z × N') (Q × M') ℂ)
    (P : Matrix (Q × M) X ℂ) (R : Matrix (Q × M') X ℂ) :
    move A B * start P R = start (A * P) (B * R) := by
  ext ⟨z,n⟩ ⟨c,x⟩
  cases n <;> fin_cases c <;>
    simp [move, start, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem finish_start [Fintype O] [Fintype N] [Fintype N']
    (A : Matrix Y (O × N) ℂ) (B : Matrix Y (O × N') ℂ)
    (P : Matrix (O × N) X ℂ) (R : Matrix (O × N') X ℂ) :
    finish A B * start P R = gate (A * P) (B * R) := by
  ext ⟨c,y⟩ ⟨d,x⟩
  fin_cases c <;> fin_cases d <;>
    simp [finish, start, gate, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem query_move [DecidableEq M] [DecidableEq M'] (K : Matrix Z Q ℂ) :
    K ⊗ₖ (1 : Matrix (M ⊕ M') (M ⊕ M') ℂ) =
      move (K ⊗ₖ (1 : Matrix M M ℂ)) (K ⊗ₖ (1 : Matrix M' M' ℂ)) := by
  ext ⟨z,n⟩ ⟨q,m⟩
  cases n <;> cases m <;> simp [move, Matrix.one_apply]

theorem start_iso [Fintype Q] [Fintype M] [Fintype M'] [DecidableEq X]
    {P : Matrix (Q × M) X ℂ} {R : Matrix (Q × M') X ℂ} (hp : Pᴴ * P = 1) (hr : Rᴴ * R = 1) :
    (start P R)ᴴ * start P R = 1 := by
  have h := finish_start Pᴴ Rᴴ P R
  simpa only [finish, conjTranspose_conjTranspose, hp, hr, gate_same, Matrix.one_kronecker_one]
    using h

theorem finish_iso [Fintype Y] [DecidableEq O] [DecidableEq N] [DecidableEq N']
    {P : Matrix Y (O × N) ℂ} {R : Matrix Y (O × N') ℂ} (hp : Pᴴ * P = 1) (hr : Rᴴ * R = 1) :
    (finish P R)ᴴ * finish P R = 1 := by
  ext ⟨o,n⟩ ⟨q,m⟩
  have hP (a b : O × N) := congrFun (congrFun hp a) b
  have hR (a b : O × N') := congrFun (congrFun hr a) b
  cases n <;> cases m <;>
    simp [finish, start, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] <;>
    first | simpa [Matrix.mul_apply, Matrix.one_apply] using hP (_,_) (_,_)
          | simpa [Matrix.mul_apply, Matrix.one_apply] using hR (_,_) (_,_)

theorem move_iso [Fintype Z] [Fintype N] [Fintype N'] [DecidableEq Q] [DecidableEq M]
    [DecidableEq M'] {P : Matrix (Z × N) (Q × M) ℂ} {R : Matrix (Z × N') (Q × M') ℂ}
    (hp : Pᴴ * P = 1) (hr : Rᴴ * R = 1) : (move P R)ᴴ * move P R = 1 := by
  rw [move_adj, move_mul, hp, hr]
  ext ⟨z,n⟩ ⟨q,m⟩
  cases n <;> cases m <;> simp [move, Matrix.one_apply]

end

end QuantumSwitch.Accuracy.TwoSided.Routing.Arm
