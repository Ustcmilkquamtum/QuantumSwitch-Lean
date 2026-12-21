import Accuracy.Optimal.Precision.Pull

/-!
# Finite supported registers

A private memory at a cut is the range of a projector. Restricting
to its actual range keeps the update isometric on every input of the
live register, including superpositions of all allowed histories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

structure Carrier {X : Type} [Fintype X] (P : CMatrix X) where
  space : Register
  put : Matrix X space ℂ
  iso : putᴴ * put = 1
  image : put * putᴴ = P

namespace Carrier

variable {X : Type} [Fintype X] [DecidableEq X] {P : CMatrix X}

theorem diagonal_exists (d : X → ℂ) (h : ∀ i, d i = 0 ∨ d i = 1) :
    Nonempty (Carrier (Matrix.diagonal d)) := by
  classical
  let J := {i : X // d i = 1}
  let W : Matrix X J ℂ := Matrix.of fun x y => if x = y.val then 1 else 0
  refine ⟨Register.of J,W,?_,?_⟩
  · ext i j
    have he : j.val = i.val ↔ i = j := ⟨fun he => Subtype.ext he.symm,fun he => by rw [he]⟩
    simp [W,Matrix.one_apply,Matrix.mul_apply,apply_ite star,he]
  · ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply]
    rcases h i with hi|hi
    · have hn (y : J) : i ≠ y.val := fun he => zero_ne_one (α := ℂ)
        (hi.symm.trans ((congrArg d he).trans y.property))
      simp [W,hn,hi]
    · let u : J := ⟨i,hi⟩
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · simp [W,u,hi,apply_ite star,eq_comm]
      · intro y _ hy
        have hn : i ≠ y.val := fun h' => hy (Subtype.ext h'.symm)
        simp [W,hn]

theorem exists_of_projection (hp : IsStarProjection P) : Nonempty (Carrier P) := by
  classical
  have h : P.IsHermitian := hp.isSelfAdjoint
  let U : CMatrix X := h.eigenvectorUnitary
  let d (i : X) := (h.eigenvalues i : ℂ)
  have hl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have hr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have he : P = U * Matrix.diagonal d * Uᴴ := by
    change P = U * Matrix.diagonal d * star U
    simpa [U,d,Function.comp_def,Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have hd : Uᴴ * P * U = Matrix.diagonal d := by
    rw [he,Matrix.mul_assoc U,← Matrix.mul_assoc,hl,Matrix.one_mul,
      Matrix.mul_assoc,hl,Matrix.mul_one]
  have hs : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [← hd, Matrix.mul_assoc _ U, ← Matrix.mul_assoc U _ _, ← Matrix.mul_assoc U Uᴴ,hr,
      Matrix.one_mul,← Matrix.mul_assoc _ P _,Matrix.mul_assoc Uᴴ, hp.isIdempotentElem.eq]
  have ht (x : X) : d x = 0 ∨ d x = 1 := by
    have hx := congrArg (fun M => M x x) hs
    simp at hx
    exact mul_eq_zero.mp (show d x * (d x - 1) = 0 by rw [mul_sub,hx,mul_one,sub_self]) |>.imp_right sub_eq_zero.mp
  obtain ⟨W⟩ := diagonal_exists d ht
  refine ⟨W.space,U * W.put,Iso.chain hl W.iso,?_⟩
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc U W.put,W.image,← he]

def ofProjection (hp : IsStarProjection P) : Carrier P :=
  Classical.choice (exists_of_projection hp)

omit [DecidableEq X] in
theorem fixed (D : Carrier P) : P * D.put = D.put := by
  calc
    _ = D.put * D.putᴴ * D.put := congrArg (· * D.put) D.image.symm
    _ = _ := by rw [Matrix.mul_assoc,D.iso,Matrix.mul_one]

omit [DecidableEq X] in
theorem restrict_lower (D : Carrier P) {V : CMatrix X} (h : P ≤ V) :
    1 ≤ Iso.back D.put V := by
  have hs : Iso.back D.put P = 1 := by
    rw [Iso.back,Matrix.mul_assoc,D.fixed,D.iso]
  exact hs.symm.le.trans (Iso.back_mono _ h)

end Carrier

end QuantumSwitch.Accuracy.Optimal.Precision
