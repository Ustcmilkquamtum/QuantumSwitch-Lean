import Accuracy.Optimal.Moments.GramMat
import Accuracy.Optimal.Moments.Amplify

/-! # Directions on Gram blocks and derivatives of Kronecker products -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {T I J U : Type} [Fintype T] [DecidableEq T] {f g : CMatrix T → ℂ}

variable {R S : Type} {A : Matrix I J ℂ} {B : Matrix R S ℂ}
  {F : ℂ → Matrix I J ℂ} {G : ℂ → Matrix R S ℂ}

theorem Tangent.kron (h : Tangent F A) (g : Tangent G B) :
    Tangent (fun z => F z ⊗ₖ G z) ((A ⊗ₖ G 0)+(F 0 ⊗ₖ B)) := by
  intro i j
  exact (h i.1 j.1).mul (g i.2 j.2)

theorem Tangent.constant (A : Matrix I J ℂ) : Tangent (fun _ => A) 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem Tangent.plus {Q : ℂ → Matrix I J ℂ} {D : Matrix I J ℂ}
    (h : Tangent F A) (g : Tangent Q D) :
    Tangent (fun z => F z + Q z) (A + D) := fun i j => (h i j).add (g i j)

theorem Tangent.sum {P : U → ℂ → Matrix I J ℂ} {D : U → Matrix I J ℂ}
    (s : Finset U) (hp : ∀ u, Tangent (P u) (D u)) :
    Tangent (fun z => ∑ u ∈ s, P u z) (∑ u ∈ s, D u) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun u _ => hp u i j

theorem Tangent.times {f : ℂ → ℂ} {a : ℂ} (h : HasDerivAt f a 0)
    (A : Matrix I J ℂ) : Tangent (fun z => f z • A) (a • A) :=
  fun i j => h.mul_const (A i j)

theorem single_right (K : CMatrix T) (i j a b : T) :
    (K * Matrix.single i j (1:ℂ)) a b = if b = j then K a i else 0 := by
  by_cases h : b = j
  · subst b; simp [Matrix.mul_apply,Matrix.single_apply,mul_ite]
  simp [Matrix.mul_apply,h,Ne.symm h]

theorem flow_entry (K : CMatrix T) (i j a b : T) :
    HasDerivAt (fun z => flowAt i j K z a b) (if b = j then K a i else 0) 0 := by
  have he := ((Tangent.affine 1 (Matrix.single i j (1:ℂ))).left K) a b
  rw [single_right] at he
  exact he

variable {k : ℕ}

def corner (c : Bit) (K : CMatrix (Data k)) : CMatrix (Fin k) :=
  K.submatrix (Prod.mk c) (Prod.mk c)

theorem corner_poly (c : Bit) : PolyK (corner (k := k) c) :=
  fun i j => Algebraic.entry (c,i) (c,j)

theorem corner_same (c : Bit) (K : CMatrix (Data k)) (i j : Fin k) :
    Tangent (fun z => corner c (flowAt (c,i) (c,j) K z))
      (corner c K * Matrix.single i j 1) := by
  intro a b
  rw [single_right]
  simpa [corner] using!
    flow_entry K (c,i) (c,j) (c,a) (c,b)

theorem corner_other {c e : Bit} (h : c ≠ e) (K : CMatrix (Data k)) (i j : Fin k) :
    Tangent (fun z => corner c (flowAt (c,i) (e,j) K z)) 0 := by
  intro a b
  simpa [corner,h] using! flow_entry K (c,i) (e,j) (c,a) (c,b)

end QuantumSwitch.Accuracy.Optimal.Moments
