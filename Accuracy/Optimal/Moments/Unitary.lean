import Accuracy.Optimal.Moments.Energy

/-!
# Conservation of the full norm

No projection onto a correct answer is made in this computation.
In particular all private test failures are included.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped Kronecker MatrixOrder ComplexOrder

variable {k q : ℕ}

namespace Slot
variable {X Y : Register} (S : Slot k X Y)

def install (J : Matrix Y S.Wire ℂ) : Matrix (Release k × Y) X ℂ :=
  ((1 : CMatrix (Release k)) ⊗ₖ J) * S.pre

theorem install_apply (J : Matrix Y S.Wire ℂ) (o : Release k × Y) (x : X) :
    S.install J o x = ∑ b, J o.2 b * S.pre (o.1,b) x := by
  simp [install, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem eval_eq (V : Basis k) :
    S.eval V = S.install (S.post * S.frame V.val) := by
  ext o x
  rw [S.install_apply]
  simp only [eval, Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem factor (V : Basis k) : S.eval V =
    ((1 : CMatrix (Release k)) ⊗ₖ S.post) *
    ((1 : CMatrix (Release k)) ⊗ₖ S.frame V.val) * S.pre := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, S.eval_eq,install]

variable {S}

theorem Isometric.eval (h : S.Isometric) (V : Basis k) :
    (S.eval V)ᴴ * S.eval V = 1 := by
  let J := S.post * S.frame V.val
  have hj : Jᴴ * J = 1 := by
    unfold J
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ S.postᴴ,
      h.2, Matrix.mul_one, S.frame_iso]
  rw [S.eval_eq,install,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),
    ← Matrix.mul_kronecker_mul,hj,Matrix.one_mul,Matrix.one_kronecker_one,
    Matrix.mul_one,h.1]

end Slot

namespace Chain
variable {P : Chain k q}

theorem Split.step_iso (D : P.Split) (s : Fin q) (V : Basis k) :
    (P.step s V)ᴴ * P.step s V = 1 := by
  rw [D.same]
  exact (D.iso s).eval V

theorem Split.lift_iso (D : P.Split) (s : Fin q) (V : Basis k) :
    (P.lift s V)ᴴ * P.lift s V = 1 := by
  have h := P.back_lift s V 1 1
  simpa only [back,power_one,Matrix.one_kronecker_one,Matrix.mul_one,D.step_iso] using h

theorem Split.weight_eq (D : P.Split) (V : Basis k) (t : Fin (q+1)) :
    weight (P.state V t) = weight P.start := by
  induction t using Fin.induction with
  | zero =>
    have h := P.energy_zero V 1 1
    rw [power_one, Matrix.one_kronecker_one,energy_one] at h
    exact (energy_one (P.state V 0)).symm.trans h
  | succ s ih =>
    rw [P.state_mulVec,← energy_one,energy_pull, Matrix.mul_one,D.lift_iso,energy_one,ih]

theorem Split.run_weight (D : P.Split) (V : Basis k) :
    weight (P.run V) = weight P.start :=
  D.weight_eq V (Fin.last q)

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
