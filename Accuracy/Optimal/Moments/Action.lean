import Accuracy.Optimal.Moments.Tangent
import Accuracy.Optimal.Moments.Layers
import Accuracy.Optimal.Moments.Extract

/-!
# A common interface to the two tensor actions

Only the differential at the identity is used. The action is defined
on all matrices, including singular substitutions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared
open scoped Kronecker

structure WordAct (T X : Type) [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] where
  act : CMatrix T → CMatrix X
  gen : CMatrix T →ₗ[ℂ] CMatrix X
  one : act 1 = 1
  mul : ∀ A B, act A * act B = act (A * B)
  adj : ∀ A, (act A)ᴴ = act Aᴴ
  gen_adj : ∀ A, (gen A)ᴴ = gen Aᴴ
  deriv : ∀ A, Tangent (fun z => act (1+z • A)) (gen A)

namespace WordAct

variable {T X Y : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (R : WordAct T X)

def unit (i j : T) : CMatrix X := R.gen (Matrix.single i j 1)

@[simp] theorem unit_adj (i j : T) : (R.unit i j)ᴴ = R.unit j i := by
  rw [unit,gen_adj,Matrix.conjTranspose_single,star_one,unit]

theorem move (g A B : CMatrix T) (h : g*A = B*g) :
    R.act g * R.gen A = R.gen B * R.act g := by
  apply (R.deriv A).intertwine (R.deriv B)
  intro z
  rw [R.mul,R.mul,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,h]

theorem conjugate (g A H : CMatrix T) (h : H*g = 1) :
    R.act g * R.gen A = R.gen (g*A*H) * R.act g :=
  R.move _ _ _ (by rw [mul_assoc,h,mul_one])

theorem lie (A B : CMatrix T) : R.gen A * R.gen B - R.gen B * R.gen A = R.gen (A*B-B*A) := by
  have hm (g : CMatrix T) : R.act g * R.gen (B*g) = R.gen (g*B) * R.act g :=
    R.move g (B*g) (g*B) (mul_assoc _ _ _).symm
  have h₁ := (R.deriv A).mul (Tangent.affine (R.gen B) (R.gen (B*A)))
  have h₂ := (Tangent.affine (R.gen B) (R.gen (A*B))).mul (R.deriv A)
  have he (z : ℂ) : R.act (1+z • A) * (R.gen B + z • R.gen (B*A)) =
      (R.gen B + z • R.gen (A*B)) * R.act (1+z • A) := by
    simpa only [mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,
      map_add,map_smul] using hm (1+z • A)
  simp_rw [he] at h₁
  have hh := h₁.unique h₂
  simp only [zero_smul,add_zero,R.one,one_mul,mul_one] at hh
  rw [map_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr hh

def right (Y : Type) [Fintype Y] [DecidableEq Y] : WordAct T (X × Y) where
  act A := R.act A ⊗ₖ (1 : CMatrix Y)
  gen := {
    toFun := fun A => R.gen A ⊗ₖ (1 : CMatrix Y)
    map_add' := by intros; ext; simp [add_mul]
    map_smul' := by intros; ext; simp [mul_assoc] }
  one := by rw [R.one,Matrix.one_kronecker_one]
  mul A B := by rw [← Matrix.mul_kronecker_mul,R.mul,one_mul]
  adj A := by rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,R.adj]
  gen_adj A := by
    change (R.gen A ⊗ₖ (1 : CMatrix Y))ᴴ = _
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,R.gen_adj]
    rfl
  deriv A := (R.deriv A).tensor_right Y

def left (Y : Type) [Fintype Y] [DecidableEq Y] : WordAct T (Y × X) where
  act A := (1 : CMatrix Y) ⊗ₖ R.act A
  gen := {
    toFun := fun A => (1 : CMatrix Y) ⊗ₖ R.gen A
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm] }
  one := by rw [R.one,Matrix.one_kronecker_one]
  mul A B := by rw [← Matrix.mul_kronecker_mul,R.mul,one_mul]
  adj A := by rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,R.adj]
  gen_adj A := by
    change ((1 : CMatrix Y) ⊗ₖ R.gen A)ᴴ = _
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,R.gen_adj]
    rfl
  deriv A := (R.deriv A).tensor_left Y

theorem intertwine {S : WordAct T Y} (L : Matrix Y X ℂ) (h : ∀ g, L * R.act g = S.act g * L)
    (A : CMatrix T) : L * R.gen A = S.gen A * L :=
  (R.deriv A).intertwine (S.deriv A) _ (fun _ => h _)

end WordAct
end QuantumSwitch.Accuracy.Optimal.Moments
