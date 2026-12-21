import Accuracy.Optimal.Moments.Blocks
import Accuracy.Lower.Frame.MatrixBounds

/-!
# Selecting two directions without reading the group

The two columns of the choice may coincide on X. The embedding remains
isometric because the group is kept. Extending a matrix by zero is used
for generators, and extending by the identity for a group action.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

structure Axes (k : ℕ) where
  dir : Bit → Fin k → ℂ
  unit : ∀ b, weight (dir b) = 1

namespace Axes

variable {k : ℕ} (u : Axes k)

def embed : Matrix (Release k) (Data k) ℂ :=
  Matrix.of fun r a =>
    match r with
    | none => 0
    | some (b,x,i) => if (b,i) = a then u.dir b x else 0

@[simp] theorem none_apply (a : Data k) : u.embed none a = 0 := rfl

@[simp] theorem some_apply (a : Data k) (c : Bit) (x i : Fin k) :
    u.embed (some (c,x,i)) a = if (c,i) = a then u.dir c x else 0 := rfl

theorem isometry : u.embedᴴ * u.embed = 1 := by
  ext ⟨c,i⟩ ⟨b,j⟩
  have h := overlap_self (u.dir c)
  rw [u.unit,Complex.ofReal_one] at h
  rw [Matrix.mul_apply,Fintype.sum_option]
  simp only [Matrix.conjTranspose_apply,none_apply,star_zero,zero_mul,zero_add,
    Fintype.sum_prod_type, some_apply, apply_ite star, Prod.mk.injEq,
    ite_and,ite_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  by_cases hb : c = b
  · subst b
    by_cases hj : i = j
    · subst j
      simpa [overlap] using h
    · simp [hj]
  · simp [hb]

def place (A : CMatrix (Data k)) : CMatrix (Release k) := u.embed * A * u.embedᴴ
def select := u.place 1
def represent (A : CMatrix (Data k)) := (1 : CMatrix (Release k)) - u.select + u.place A
def unitOp (a b : Data k) := u.place (Matrix.single a b (1:ℂ))

@[simp] theorem place_one : u.place 1 = u.select := rfl

theorem select_eq : u.select = u.embed * u.embedᴴ := by
  rw [select, place,Matrix.mul_one]

theorem place_mul (A B : CMatrix (Data k)) :
    u.place A * u.place B = u.place (A*B) := by
  unfold place
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u.embedᴴ,u.isometry,Matrix.one_mul]

@[simp] theorem place_adjoint (A : CMatrix (Data k)) :
    (u.place A)ᴴ = u.place Aᴴ := by simp [place, Matrix.mul_assoc]

@[simp] theorem select_adjoint : u.selectᴴ = u.select := by simp [select_eq]

@[simp] theorem select_left (A : CMatrix (Data k)) : u.select * u.place A = u.place A := by
  rw [select,place_mul,Matrix.one_mul]

@[simp] theorem select_right (A : CMatrix (Data k)) : u.place A * u.select = u.place A := by
  rw [select,place_mul,Matrix.mul_one]

@[simp] theorem select_sq : u.select * u.select = u.select := u.select_left 1

theorem select_bound : Bound 1 u.select := Bound.projection _ u.select_adjoint u.select_sq

@[simp] theorem represent_one : u.represent 1 = 1 := by
  rw [represent, place_one,sub_add_cancel]

theorem represent_mul (A B : CMatrix (Data k)) :
    u.represent A * u.represent B = u.represent (A*B) := by
  simp only [represent,add_mul,mul_add,mul_sub,sub_mul,Matrix.one_mul,Matrix.mul_one,
    select_left,select_right,select_sq,place_mul]
  abel

@[simp] theorem represent_adjoint (A : CMatrix (Data k)) :
    (u.represent A)ᴴ = u.represent Aᴴ := by simp [represent]

theorem unitOp_entry (a b : Data k) (r s : Release k) :
    u.unitOp a b r s = u.embed r a * conj (u.embed s b) := by
  simp [unitOp,place,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

@[simp] theorem unitOp_adjoint (a b : Data k) : (u.unitOp a b)ᴴ = u.unitOp b a := by
  simp [unitOp]

theorem unitOp_mul (a b c d : Data k) :
    u.unitOp a b * u.unitOp c d = if b = c then u.unitOp a d else 0 := by
  unfold unitOp
  rw [place_mul]
  by_cases h : b = c
  · subst c
    simp
  · have hz : Matrix.single a b (1:ℂ) * Matrix.single c d 1 = 0 := by
      ext i j
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and,h]
    simp [hz,h,place]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
