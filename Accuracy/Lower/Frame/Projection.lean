import Accuracy.Lower.Frame.MatrixBounds
import Accuracy.Lower.Frame.Slope

/-!
# Reshaping the metric projection

Rearrange the two row and two column indices of P to obtain the
endpoint correlation C. A contraction bound for P gives the four
one-site partial trace bounds for C by applying the transpose of
P to vector slices. No self-adjointness of C is used.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate

variable {k : ℕ}

/-- Reverse the directed colour transfer and transpose the matrix units. -/
def turn (P : CMatrix (Pair k)) : CMatrix (Pair k) :=
  Matrix.of fun i j => conj (P i.swap j.swap)

theorem turn_bound {P : CMatrix (Pair k)} (h : Bound 1 P) : Bound 1 (turn P) :=
  (h.permute (Equiv.prodComm _ _) (Equiv.prodComm _ _)).conjugate

theorem turn_mul (A B : CMatrix (Pair k)) : turn A * turn B = turn (A * B) := by
  ext p q
  simp only [turn, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
  exact (Equiv.prodComm _ _).sum_comp (fun u => conj (A p.swap u) * conj (B u q.swap))

@[simp] theorem turn_zero : turn (0 : CMatrix (Pair k)) = 0 := by ext; simp [turn]

theorem turn_horizontal (G : Geometry k) {P : CMatrix (Pair k)} (h : G.Z * P = 0) :
    G.face 1 0 * turn P = 0 := by
  have he : G.face 1 0 = turn G.Z := by ext u r; exact G.face_reverse u r
  rw [he, turn_mul, h, turn_zero]

/-- The matrix C acting on R and the selected private Y register. -/
def endpoint (P : CMatrix (Pair k)) : CMatrix (Pair k) :=
  Matrix.of fun u v => (k : ℂ)⁻¹ * P (u.1,v.1) (u.2,v.2)

theorem endpoint_adjoint (P : CMatrix (Pair k)) : (endpoint P)ᴴ = endpoint (turn P) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [endpoint, turn]

/-- Raw array with the second input coordinate placed on the output side.
Its Gram matrix is the one-site partial trace. -/
def flat (P : CMatrix (Pair k)) : Matrix (Fin k × Pair k) (Fin k) ℂ :=
  Matrix.of fun u j => P (u.1,j) u.2

def leg (P : CMatrix (Pair k)) : Matrix (Pair k × Fin k) (Fin k) ℂ :=
  Matrix.of fun u j => endpoint P u.1 (j,u.2)

private def slice (i : Fin k) (v : Fin k → ℂ) (z : Pair k) :=
  if i = z.1 then v z.2 else 0

private theorem slice_weight (i : Fin k) (v : Fin k → ℂ) :
    weight (slice i v) = weight v := by
  simp [weight, slice, Fintype.sum_prod_type, apply_ite (‖·‖), ite_pow]

theorem flat_bound {P : CMatrix (Pair k)} (h : Bound 1 P) :
    Bound (k : ℝ) (flat P) := by
  intro v
  have he (i : Fin k) : (fun z => (flat P *ᵥ v) (i,z)) = Pᵀ *ᵥ slice i v := by
    funext z
    simp [flat, slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [weight_prod]
  calc
    _ ≤ ∑ _ : Fin k, weight v := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he]
      simpa only [slice_weight, one_mul] using h.transpose (by norm_num) (slice i v)
    _ = _ := by simp

theorem leg_bound [NeZero k] {P : CMatrix (Pair k)} (h : Bound 1 P) :
    Bound (k : ℝ)⁻¹ (leg P) := by
  have hp := ((flat_bound h).permute (Equiv.refl _) (Equiv.prodAssoc (Fin k) (Fin k) (Fin k))).scalar
    ((k : ℂ)⁻¹)
  have he : ‖(k : ℂ)⁻¹‖ ^ 2 * (k : ℝ) = (k : ℝ)⁻¹ := by
    simp only [norm_inv, Complex.norm_natCast]
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  rw [he] at hp
  exact hp

def rowOp (P : CMatrix (Pair k)) : Matrix (Fin k) (Fin k × Pair k) ℂ :=
  Matrix.of fun i p => P (i,p.1) p.2

theorem row_bound {P : CMatrix (Pair k)} (h : Bound 1 P) :
    Bound (k : ℝ) (rowOp P) := by
  let Q : CMatrix (Pair k) := Matrix.of fun i j => P i.swap j
  have hq : Bound 1 Q := h.permute (Equiv.refl _) (Equiv.prodComm _ _)
  exact (flat_bound hq).transpose (by positivity)

end QuantumSwitch.Accuracy.Lower.Frame
