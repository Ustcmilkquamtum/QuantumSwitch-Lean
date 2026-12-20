import Accuracy.TwoSidedCorrection.PortTrace

/-!
# Covariance of the ordered Bell images

Rotation on the input is paired with conjugate rotation on each sender.
The unpaired slots retain their increasing order in this calculation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Young Young.Bell Finset
open scoped Kronecker

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def rotate (U : Matrix T T ℂ) (n : ℕ) :=
  Words.tensor (fun _ : Fin n => Uᴴᵀ)

omit [Fintype T] [DecidableEq T] in
theorem rotate_adjoint (U : Matrix T T ℂ) :
    (rotate U n)ᴴ = rotate Uᴴ n := by
  rw [rotate, rotate, Words.tensor_adjoint]
  rfl

theorem rotate_iso (U : Matrix T T ℂ) (hu : Uᴴ * U = 1) :
    (rotate U n)ᴴ * rotate U n = 1 := by
  rw [rotate_adjoint, rotate, rotate, Words.tensor_mul]
  simp only [conjTranspose_conjTranspose, ← Matrix.transpose_mul, hu, Matrix.transpose_one,
    Words.tensor_one]

theorem insertion_rotate (U : Matrix T T ℂ) (hu : Uᴴ * U = 1) (s : Fin (n+1)) :
    (U ⊗ₖ rotate U (n+1)) * insertion T s = insertion T s * rotate U n := by
  have hh : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let e : Words (n+1) T ≃ T × Words n T :=
    (Equiv.funSplitAt s T).trans
      ((Equiv.refl T).prodCongr ((finSuccAboveEquiv s).symm.arrowCongr (Equiv.refl T)))
  ext ⟨x,w⟩ u
  let z : ℂ := ((Real.sqrt (Fintype.card T))⁻¹ : ℂ)
  let f (b : T × Words n T) :=
    (U x b.1 * star (U (w s) b.1)) * (rotate U n (w ∘ s.succAbove) b.2 * z)
  have ha (v : Words (n+1) T) :
      (∑ y, (U ⊗ₖ rotate U (n+1)) (x,w) (y,v) * insertion T s (y,v) u) =
        if (e v).2 = u then f (e v) else 0 := by
    change _ = if v ∘ s.succAbove = u then
      (U x (v s) * star (U (w s) (v s))) *
        (rotate U n (w ∘ s.succAbove) (v ∘ s.succAbove) * z) else 0
    by_cases hv : v ∘ s.succAbove = u
    · simp only [insertion_entry, hv, and_true, Matrix.kronecker_apply, mul_ite,
        mul_zero, sum_ite_eq', mem_univ, ite_true, rotate, Words.tensor_entry,
        transpose_apply, conjTranspose_apply]
      rw [Fin.prod_univ_succAbove _ s]
      simp only [← hv, Function.comp_apply, z, mul_assoc]
    simp [insertion_entry, hv]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm, sum_congr rfl (fun v _ => ha v)]
  rw [show (∑ v, if (e v).2 = u then f (e v) else 0) =
      ∑ b : T × Words n T, if b.2 = u then f b else 0 from
        e.sum_comp (fun b => if b.2 = u then f b else 0), Fintype.sum_prod_type]
  have h : (∑ y, U x y * star (U (w s) y)) = (1 : Matrix T T ℂ) x (w s) := by
    simpa only [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hh x) (w s)
  simp only [sum_ite_eq', mem_univ, ite_true, f, ← Finset.sum_mul, h]
  by_cases hx : x = w s <;>
    simp [Matrix.one_apply, hx, Matrix.mul_apply, insertion_entry, z, mul_comm]

theorem residual_rotate (U : Matrix T T ℂ) (hu : Uᴴ * U = 1) (μ : YoungDiagram) :
    Commute (residual T n μ) (U ⊗ₖ rotate U (n+1)) := by
  have ha (s : Fin (n+1)) : (insertion T s)ᴴ * (U ⊗ₖ rotate U (n+1)) =
      rotate U n * (insertion T s)ᴴ := by
    have hh : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, mul_eq_one_comm.mp hu]
    simpa only [conjTranspose_mul, conjTranspose_kronecker, rotate_adjoint,
      conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (insertion_rotate Uᴴ hh s)
  unfold Commute SemiconjBy
  rw [residual, Matrix.sum_mul, Matrix.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hc : schur T n μ * rotate U n = rotate U n * schur T n μ :=
    (schur_tensor μ n _).eq
  rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, Matrix.mul_assoc (insertion T s),
    hc, ← Matrix.mul_assoc, ← insertion_rotate U hu]
  simp only [Matrix.mul_assoc]

theorem sector_rotate (U : Matrix T T ℂ) (ν : YoungDiagram) :
    Commute (sector T n ν) (U ⊗ₖ rotate U (n+1)) := by
  unfold Commute SemiconjBy
  rw [sector, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, rotate, (schur_tensor ν _ _).eq]

theorem image_rotate (U : Matrix T T ℂ) (hu : Uᴴ * U = 1) (μ ν : YoungDiagram) :
    Commute (image T n μ ν) (U ⊗ₖ rotate U (n+1)) := by
  have h := (sector_rotate (n := n) U ν).mul_left (residual_rotate U hu μ)
  unfold Commute SemiconjBy
  rw [image, weight, Matrix.smul_mul, Matrix.mul_smul, h.eq]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
