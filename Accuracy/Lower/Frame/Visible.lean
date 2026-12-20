import Accuracy.Lower.Frame.Output
import Accuracy.Lower.Frame.Columns

/-!
# The physical and compressed visible output

We keep the same ambient output register throughout. The compressed
k-dimensional output occupies the fixed subspace (0,0,0,j), and the
analysis map is the adjoint of the partial isometry from this subspace
to the required physical control, stage and frame colour.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

abbrev Sys (k : ℕ) := (Wire k).controlled
abbrev Protocol (k n : ℕ) := Comb (Wire k) (Sys k) (Sys k) n

variable {k n : ℕ}

def slot (i : Fin k) : Visible k := (0,0,0,i)

def physical (b : Bit) (V : Basis k) (c : Bit) (i : Fin k) : Visible k → ℂ :=
  fun y => if y.1 = b then out V c i y.2 else 0

theorem physical_pair (b : Bit) (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (physical b V c i) (physical b V d j) = if (c,i) = (d,j) then 1 else 0 := by
  rw [← out_pair V]
  unfold overlap
  rw [Fintype.sum_prod_type]
  simp [physical]

def Q (b : Bit) (V : Basis k) (c : Bit) : CMatrix (Visible k) :=
  Matrix.of fun y x => if x = slot x.2.2.2 then physical b V c x.2.2.2 y else 0

def code (k : ℕ) : CMatrix (Visible k) :=
  Matrix.of fun i j => if i = slot i.2.2.2 ∧ i = j then 1 else 0

def proj (b : Bit) (V : Basis k) (c : Bit) : CMatrix (Visible k) :=
  Q b V c * (Q b V c)ᴴ

theorem Q_pair (b : Bit) (V : Basis k) (c d : Bit) :
    (Q b V c)ᴴ * Q b V d = if c = d then code k else 0 := by
  ext x y
  by_cases hx : x = slot x.2.2.2
  · by_cases hy : y = slot y.2.2.2
    · let i := x.2.2.2
      let j := y.2.2.2
      have h (i j : Fin k) :
          ((Q b V c)ᴴ * Q b V d) (slot i) (slot j) =
            if (c,i) = (d,j) then 1 else 0 := by
        rw [← physical_pair b V]
        simp [Matrix.mul_apply, Q, slot, overlap]
      rw [hx, hy, h]
      by_cases hc : c = d <;> simp [hc, code, slot]
    · have hne : x ≠ y := fun e => hy (e ▸ hx)
      by_cases hc : c = d <;> simp [Matrix.mul_apply, Q, hy, hc, code, hne]
  · by_cases hc : c = d <;> simp [Matrix.mul_apply, Q, hx, hc, code]

@[simp] theorem Q_self (b : Bit) (V : Basis k) (c : Bit) :
    (Q b V c)ᴴ * Q b V c = code k := by rw [Q_pair, ite_eq_left rfl]

@[simp] theorem Q_code (b : Bit) (V : Basis k) (c : Bit) :
    Q b V c * code k = Q b V c := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [Q, code, Matrix.of_apply, and_true]
    split <;> simp
  · intro i _ hi
    simp [code,hi]

theorem code_adjoint (k : ℕ) : (code k)ᴴ = code k := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [code]
  · simp [code,he,Ne.symm he]

theorem code_sq (k : ℕ) : code k * code k = code k := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · by_cases he : i = j
    · subst j
      simp only [code, Matrix.of_apply, and_true]
      split <;> simp
    · simp [code,he]
  · intro a _ ha
    simp [code,ha]

@[simp] theorem code_Q (b : Bit) (V : Basis k) (c : Bit) :
    code k * (Q b V c)ᴴ = (Q b V c)ᴴ := by
  have h := congrArg Matrix.conjTranspose (Q_code b V c)
  rwa [Matrix.conjTranspose_mul, code_adjoint] at h

theorem Q_bound (b : Bit) (V : Basis k) (c : Bit) : Bound 1 (Q b V c) := by
  intro v
  rw [one_mul]
  have he : (weight (Q b V c *ᵥ v) : ℂ) = weight (code k *ᵥ v) := by
    rw [← overlap_self, ← overlap_self, adjoint_pair (Q b V c), adjoint_pair (code k),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Q_self, code_adjoint, code_sq]
  have h := Bound.projection (code k) (code_adjoint _) (code_sq _) v
  rw [Complex.ofReal_injective he]
  simpa only [one_mul] using h

theorem Q_adjoint_bound (b : Bit) (V : Basis k) (c : Bit) : Bound 1 (Q b V c)ᴴ :=
  (Q_bound b V c).adjoint (by norm_num)

theorem proj_adjoint (b : Bit) (V : Basis k) (c : Bit) : (proj b V c)ᴴ = proj b V c := by
  simp [proj]

theorem proj_sq (b : Bit) (V : Basis k) (c : Bit) :
    proj b V c * proj b V c = proj b V c := by
  rw [proj, Matrix.mul_assoc, ← Matrix.mul_assoc (Q b V c)ᴴ, Q_self, code_Q]

theorem proj_bound (b : Bit) (V : Basis k) (c : Bit) : Bound 1 (proj b V c) :=
  Bound.projection _ (proj_adjoint b V c) (proj_sq b V c)

end QuantumSwitch.Accuracy.Lower.Frame
