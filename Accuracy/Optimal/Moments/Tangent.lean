import Accuracy.Optimal.Moments.Intertwine

/-! # Differentiating a tensor action at the identity -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared
open scoped Kronecker

variable {X Y Z : Type}

def Tangent (F : ℂ → Matrix X Y ℂ) (A : Matrix X Y ℂ) : Prop :=
  ∀ i j, HasDerivAt (fun z => F z i j) (A i j) 0

namespace Tangent

variable {F : ℂ → Matrix X Y ℂ} {G : ℂ → Matrix Y Z ℂ}
  {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ}

theorem unique {C : Matrix X Y ℂ} (h : Tangent F A) (g : Tangent F C) : A = C := by
  ext i j
  exact (h i j).unique (g i j)

theorem affine (A D : Matrix X Y ℂ) : Tangent (fun z => A + z • D) D := by
  intro i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (D i j)).const_add (A i j)

theorem tensor_right (h : Tangent F A) (Z : Type) [DecidableEq Z] :
    Tangent (fun z => F z ⊗ₖ (1 : CMatrix Z)) (A ⊗ₖ (1 : CMatrix Z)) := by
  intro i j
  exact (h i.1 j.1).mul_const ((1 : CMatrix Z) i.2 j.2)

theorem tensor_left (h : Tangent F A) (Z : Type) [DecidableEq Z] :
    Tangent (fun z => (1 : CMatrix Z) ⊗ₖ F z) ((1 : CMatrix Z) ⊗ₖ A) := by
  intro i j
  exact (h i.2 j.2).const_mul ((1 : CMatrix Z) i.1 j.1)

theorem right [Fintype Y] (h : Tangent F A) (B : Matrix Y Z ℂ) :
    Tangent (fun z => F z * B) (A * B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun a _ => (h i a).mul_const (B a j)

theorem left [Fintype X] (h : Tangent F A) (C : Matrix Z X ℂ) :
    Tangent (fun z => C * F z) (C * A) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun a _ => (h a j).const_mul (C i a)

theorem mul [Fintype Y] (h : Tangent F A) (g : Tangent G B) :
    Tangent (fun z => F z * G z) (A * G 0 + F 0 * B) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => (h i a).mul (g a j)

theorem intertwine [Fintype X] [Fintype Y] {F : ℂ → CMatrix X} {G : ℂ → CMatrix Y}
    {A : CMatrix X} {B : CMatrix Y} (h : Tangent F A) (g : Tangent G B)
    (L : Matrix Y X ℂ) (hl : ∀ t, L * F t = G t * L) : L * A = B * L := by
  have he := h.left L
  simp_rw [hl] at he
  exact he.unique (g.right L)

theorem tensorPower [DecidableEq X] (n : ℕ) (A : CMatrix X) :
    Tangent (fun z => power n (1+z • A)) (collectiveOp n A) := by
  intro i j
  have he (s : Fin n) :
      atSite s A i j =
      (∏ t ∈ Finset.univ.erase s, (1 : CMatrix X) (i t) (j t)) • A (i s) (j s) := by
    rw [atSite_entry,smul_eq_mul,mul_comm]
    simp [Matrix.one_apply,Finset.prod_boole]
  simp only [power,Words.tensor_entry,collectiveOp,Matrix.sum_apply,he]
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun t (z : ℂ) =>
      (1+z • A) (i t) (j t)) (f' := fun t => A (i t) (j t))
      (fun t _ => affine 1 A (i t) (j t))
  simpa only [zero_smul,add_zero] using h

end Tangent
end QuantumSwitch.Accuracy.Optimal.Moments
