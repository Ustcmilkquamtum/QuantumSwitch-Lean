import Accuracy.Lower.Frame.RawBlock

/-!
# Direct sums of matrix units

Stacking all the unnormalized matrix units costs exactly k in squared
norm. The row operator has the same cost before normalization. For the
row operator, folding its last index gives a permutation, so the partial
trace estimate is dimension-free.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped Kronecker

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R]

def units (k : ℕ) (R : Type) [DecidableEq R] :
    Matrix (Block k R × Fin k) (R × Fin k) ℂ :=
  Matrix.of fun i j => if i.1.2 = j.1 ∧ i.1.1 = (i.2,j.2) then 1 else 0

def collect (k : ℕ) (R : Type) [DecidableEq R] :
    Matrix (R × Fin k) (Block k R × Fin k) ℂ :=
  Matrix.of fun i j => if i.1 = j.1.2 ∧ j.1.1 = (i.2,j.2) then (k : ℂ)⁻¹ else 0

def keep (D : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (Block k S × Fin k) (Block k R × Fin k) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then D (i.1.2,i.2) (j.1.2,j.2) else 0

theorem units_bound (k : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Bound (k : ℝ) (units k R) := by
  intro v
  have h (i j : Fin k) (r : R) (a : Fin k) :
      (units k R *ᵥ v) (((i,j),r),a) = if i = a then v (r,j) else 0 := by
    by_cases ha : i = a <;>
      simp [units, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ha, ite_mul, ite_and]
  simp only [weight, Fintype.sum_prod_type, h]
  simp [apply_ite (‖·‖), ite_pow]
  rw [Finset.sum_comm]

omit [DecidableEq R] in
theorem keep_bound {a : ℝ} {D : Matrix (S × Fin k) (R × Fin k) ℂ} (h : Bound a D) :
    Bound a (keep D) := by
  let f (U : Type) := Equiv.prodAssoc (Pair k) U (Fin k)
  have he : keep D = Matrix.of fun i j => ((1 : CMatrix (Pair k)) ⊗ₖ D) (f S i) (f R j) := by
    ext i j
    simp [keep, f, Matrix.one_apply, ite_mul]
  rw [he]
  exact h.tensor_left.permute (f R) (f S)

omit [DecidableEq R] in
theorem keep_side {a : ℝ} {D : Matrix (S × Fin k) (R × Fin k) ℂ} (h : Bound a (side D)) :
    Bound a (side (keep D)) := byBlock_bound h

theorem collect_bound (k : ℕ) [NeZero k] (R : Type) [Fintype R] [DecidableEq R] :
    Bound (k : ℝ)⁻¹ (collect k R) := by
  let f := Equiv.prodCongr (Equiv.prodCongr (Equiv.prodComm (Fin k) (Fin k))
    (Equiv.refl R)) (Equiv.refl (Fin k))
  have he : collect k R = (k : ℂ)⁻¹ •
      Matrix.of fun i j => (units k R)ᴴ ((Equiv.refl _) i) (f j) := by
    ext ⟨r,i⟩ ⟨⟨⟨a,b⟩,s⟩,j⟩
    simp [collect, f, units, eq_comm, and_comm]
  rw [he]
  have hb := (((units_bound k R).adjoint (by positivity)).permute f (Equiv.refl _)).scalar
    ((k : ℂ)⁻¹)
  refine hb.mono (le_of_eq ?_)
  rw [norm_inv, Complex.norm_natCast]
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem collect_side (k : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Bound (((k : ℝ)⁻¹)^2) (side (collect k R)) := by
  let f : ((R × Fin k) × Fin k) ≃ Block k R :=
    { toFun := fun i => ((i.1.2,i.2),i.1.1)
      invFun := fun i => ((i.2,i.1.1),i.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro v
  have he : side (collect k R) *ᵥ v = (k : ℂ)⁻¹ • (fun i => v (f i)) := by
    funext i
    simp [side, collect, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_and, ite_mul, f]
  rw [he, weight_scale, weight_reindex f, norm_inv, Complex.norm_natCast]

end QuantumSwitch.Accuracy.Lower.Frame
