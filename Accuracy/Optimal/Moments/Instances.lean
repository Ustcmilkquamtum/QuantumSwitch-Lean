import Accuracy.Optimal.Moments.Action

/-! # The fixed tensor degree, direct sum and selected-site actions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker

variable {T : Type} [Fintype T] [DecidableEq T] {n k : ℕ}

def homogeneous (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) : WordAct T (Words n T) where
  act := power n
  gen := {
    toFun := collectiveOp n
    map_add' := by
      intro A B
      ext i j
      have hh := congrArg (fun Y => Y (i,()) (j,())) ((letters n Unit).map_add A B)
      simpa [letters_def] using hh
    map_smul' := by
      intro r A
      ext i j
      have hh := congrArg (fun Y => Y (i,()) (j,())) ((letters n Unit).map_smul r A)
      simpa only [letters_def, Matrix.smul_apply,Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq,mul_one] using! hh }
  one := power_one
  mul := power_mul
  adj := power_adjoint
  gen_adj A := by
    ext i j
    have h := congrArg (fun Y => Y (i,()) (j,())) (letters_adjoint n Unit A)
    simpa [letters_def,Matrix.conjTranspose_apply] using h
  deriv := Tangent.tensorPower n

def Layers.rep (L : Layers) (T : Type) [Fintype T] [DecidableEq T] : WordAct T (L.Space T) where
  act := L.action
  gen := {
    toFun := L.gen
    map_add' := by
      intro A B
      ext ⟨i,u⟩ ⟨j,v⟩
      by_cases h : i = j
      · subst j
        simp only [Layers.gen,Matrix.add_apply,Layers.diag_same]
        exact congrArg (fun Y => Y u v) ((homogeneous T (L.degree i)).gen.map_add A B)
      simp [Layers.gen,L.diag_ne _ h]
    map_smul' := by
      intro r A
      ext ⟨i,u⟩ ⟨j,v⟩
      by_cases h : i = j
      · subst j
        simp only [Layers.gen,Matrix.smul_apply,Layers.diag_same]
        exact congrArg (fun Y => Y u v) ((homogeneous T (L.degree i)).gen.map_smul r A)
      simp [Layers.gen,L.diag_ne _ h] }
  one := L.action_one
  mul := L.action_mul
  adj := L.action_adjoint
  gen_adj A := by
    change (L.gen A)ᴴ = L.gen Aᴴ
    rw [Layers.gen,Layers.gen,Layers.diag_adjoint]
    exact congrArg L.diag (funext fun i => (homogeneous T (L.degree i)).gen_adj A)
  deriv A := by
    change Tangent (fun z => L.action (1+z • A)) (L.gen A)
    rintro ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      simp only [Layers.action,Layers.gen,Layers.diag_same]
      exact Tangent.tensorPower _ _ _ _
    simp only [Layers.action,Layers.gen,L.diag_ne _ h]
    exact hasDerivAt_const _ _

namespace Axes

variable (u : Axes k)
def placement : CMatrix (Data k) →ₗ[ℂ] CMatrix (Release k) where
  toFun := u.place
  map_add' := u.place_add
  map_smul' := fun r A => u.place_scale A r

def rep (n : ℕ) : WordAct (Data k) (Tape k n) where
  act g := power n (u.represent g)
  gen := (homogeneous (Release k) n).gen.comp u.placement
  one := by rw [u.represent_one,power_one]
  mul a b := by rw [power_mul,represent_mul]
  adj a := by rw [power_adjoint,represent_adjoint]
  gen_adj a := by
    change ((homogeneous (Release k) n).gen (u.place a))ᴴ = _
    rw [WordAct.gen_adj,place_adjoint]
    rfl
  deriv a := by
    simp only [represent_add,represent_one,place_scale]
    exact Tangent.tensorPower _ _

theorem cut_rep (s : Finset (Fin n)) (g : CMatrix (Data k)) :
    u.cut s * (u.rep n).act g =
      ((homogeneous (Data k) s.card).right (Other k s)).act g * u.cut s :=
  u.cut_intertwine s g

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
