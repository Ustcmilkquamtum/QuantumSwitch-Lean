import Accuracy.Lower.Frame.Types

/-!
# Columns of the frame isometry

For each basis input the output is a sum of k simple tensors. At stage
zero, X is fresh. At stage one, Y is fresh. Stage two is reset to a
fixed stage-zero input, whose output is maximally mixed at stage one.
The reset flag stores the original input outside the active subspace.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k : ℕ}

section Pairing

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- Inner product of two sums of simple tensors, with both private
and visible indices kept separate. -/
theorem tensor_pair (α : ℂ) (u v : I → A → ℂ) (p q : I → B → ℂ) :
    (∑ b, ∑ a, conj (α * ∑ i, u i a * p i b) * (α * ∑ j, v j a * q j b)) =
      conj α * α * ∑ i, ∑ j, overlap (u i) (v j) * overlap (p i) (q j) := by
  let F (x : B × A) (y : I × I) :=
    conj α * α * ((conj (u y.1 x.2) * v y.2 x.2) * (conj (p y.1 x.1) * q y.2 x.1))
  calc
    _ = ∑ x : B × A, ∑ y : I × I, F x y := by
      simp only [Fintype.sum_prod_type, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type, overlap, Finset.mul_sum, Finset.sum_mul, F]

def left (f : A → ℂ) : A ⊕ B → ℂ := Sum.elim f (fun _ => 0)
def right (f : B → ℂ) : A ⊕ B → ℂ := Sum.elim (fun _ => 0) f

@[simp] theorem left_pair (u v : A → ℂ) :
    overlap (left (B := B) u) (left v) = overlap u v := by
  simp [overlap, Fintype.sum_sum_type, left]

@[simp] theorem right_pair (u v : B → ℂ) :
    overlap (right (A := A) u) (right v) = overlap u v := by
  simp [overlap, Fintype.sum_sum_type, right]

@[simp] theorem left_right (u : A → ℂ) (v : B → ℂ) :
    overlap (left u) (right v) = 0 := by simp [overlap, Fintype.sum_sum_type, left, right]

@[simp] theorem right_left (u : B → ℂ) (v : A → ℂ) :
    overlap (right u) (left v) = 0 := by simp [overlap, Fintype.sum_sum_type, left, right]

def ket [DecidableEq A] (a : A) : A → ℂ := fun x => if a = x then 1 else 0

@[simp] theorem ket_pair [DecidableEq A] (x y : A) :
    overlap (ket x) (ket y) = if x = y then 1 else 0 := by
  simp [overlap, ket]

end Pairing

def out (V : Basis k) (c : Bit) (j : Fin k) : Target k → ℂ :=
  fun y => if y.1 = 2 then column V c j y.2 else 0

@[simp] theorem out_pair (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (out V c i) (out V d j) = if (c,i) = (d,j) then 1 else 0 := by
  rw [← column_pair V]
  simp [overlap, out, Fintype.sum_prod_type]

@[simp] theorem stage_one_out (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (ket (1,c,i)) (out V d j) = 0 := by
  simp [overlap, out, ket, Fintype.sum_prod_type]

@[simp] theorem out_stage_one (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (out V c i) (ket (1,d,j)) = 0 := by
  simp [overlap, out, ket]

def display (V : Basis k) (u : Target k) (j : Fin k) : Target k → ℂ :=
  if u.1 = 0 then ket (1,u.2.1,j)
  else if u.1 = 1 then out V u.2.1 j
  else ket (1,0,j)

namespace Geometry

def record (G : Geometry k) (u : Target k) (j : Fin k) : Private k → ℂ :=
  if u.1 = 0 then left (G.recVec u.2.1 j u.2.2)
  else if u.1 = 1 then left (G.recVec u.2.1 u.2.2 j)
  else right (ket (u.2.1,j,u.2.2))

def kraus (G : Geometry k) (V : Basis k) : Oracle k :=
  fun e => Matrix.of fun y u => bell k * ∑ j, display V u j y * G.record u j e

theorem kraus_pair (G : Geometry k) (V : Basis k) (u v : Target k) :
    (∑ e, ∑ y, conj (G.kraus V e y u) * G.kraus V e y v) =
      (k : ℂ)⁻¹ * ∑ i, ∑ j, overlap (display V u i) (display V v j) *
        overlap (G.record u i) (G.record v j) := by
  simp only [kraus, Matrix.of_apply, tensor_pair, conj_bell, bell_sq]

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
