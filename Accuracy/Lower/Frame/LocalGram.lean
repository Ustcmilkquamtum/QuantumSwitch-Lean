import Accuracy.Lower.Frame.Marked

/-!
# Local Gram matrices with arbitrary earlier histories

Fix all earlier fillings separately on the bra and the ket. When the
suffix is isometric, replacing the query at time s on the two sides
affects the Gram matrix only through the local mixed Gram matrix at s.
The dependence is complex linear. This is the reduction needed for
positive operator inequalities at a newly emitted record.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix Function
open scoped ComplexConjugate Kronecker

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S]

private def localZero (R : Register) (U : Matrix (T × R) X ℂ) :
    CMatrix T →ₗ[ℂ] CMatrix X where
  toFun D := Uᴴ * (D ⊗ₖ (1 : CMatrix R)) * U
  map_add' _ _ := by simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    RingHom.id_apply]

private def localNext (R : Register) (U : Matrix (T × R) X ℂ) (A B : E → CMatrix T)
    (L : CMatrix T →ₗ[ℂ] CMatrix (T × R)) : CMatrix T →ₗ[ℂ] CMatrix X where
  toFun D := Uᴴ * (∑ e, (A e ⊗ₖ (1 : CMatrix R))ᴴ * L D * (B e ⊗ₖ (1 : CMatrix R))) * U
  map_add' _ _ := by simp only [map_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, RingHom.id_apply]

theorem gram_local (c : Comb T X Y n) (A B : Family T E n) (s : Fin n)
    (ht : ∀ j, s < j → innerStep (A j) (B j) = 1) :
    ∃ L : CMatrix T →ₗ[ℂ] CMatrix X, ∀ F H : E → CMatrix T,
      gram c (update A s F) (update B s H) = L (innerStep F H) := by
  induction c with
  | finish _ _ _ => exact Fin.elim0 s
  | @step X Y n R U hu c ih =>
    cases s using Fin.cases with
    | zero =>
      refine ⟨localZero R U, ?_⟩
      intro F H
      have he := gram_one c (fun j => A j.succ) (fun j => B j.succ)
        (fun j => ht j.succ (Fin.succ_pos _))
      rw [gram_step]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), he,
        Matrix.mul_one, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one]
      change Uᴴ * _ * U = Uᴴ * (innerStep F H ⊗ₖ (1 : CMatrix R)) * U
      congr 2
      ext ⟨a,i⟩ ⟨b,j⟩
      simp [innerStep, Matrix.sum_apply, Finset.sum_mul]
    | succ s =>
      obtain ⟨L,hL⟩ := ih (fun j => A j.succ) (fun j => B j.succ) s
        (fun j hj => ht j.succ (Fin.succ_lt_succ_iff.mpr hj))
      refine ⟨localNext R U (A 0) (B 0) L, ?_⟩
      intro F H
      have he (A : Family T E (n+1)) (F : E → CMatrix T) :
          (fun j : Fin n => update A s.succ F j.succ) =
            update (fun j => A j.succ) s F := by
        funext j
        by_cases hj : j = s <;> simp [hj]
      rw [gram_step, he, he, hL]
      simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
      rfl

/-- A local replacement can read and change a spectator in addition to
the visible target and memory. -/
abbrev Rule (T : Register) (E R S : Type) := S → R → E → CMatrix T

def insertAt (c : Comb T X Y n) (s : Fin n) (F : Rule T E R S) (A : Family T E n)
    (r : R) (x : X) : Space c E S → ℂ :=
  ∑ a, atom c (update A s (F a r)) a x

def effect (F : Rule T E R S) : CMatrix (R × T) :=
  Matrix.of fun u v => (∑ a, innerStep (F a u.1) (F a v.1)) u.2 v.2

omit [Fintype R] [DecidableEq R] in
theorem replace_pair (c : Comb T X Y n) (A B : Family T E n) (s : Fin n)
    (L : CMatrix T →ₗ[ℂ] CMatrix X)
    (hL : ∀ F H, gram c (update A s F) (update B s H) = L (innerStep F H))
    (F : Rule T E R S) (r t : R) (x y : X) :
    overlap (insertAt c s F A r x) (insertAt c s F B t y) =
      L (corner (effect F) r t) x y := by
  have he : corner (effect F) r t = ∑ a, innerStep (F a r) (F a t) := by
    ext i j
    rfl
  rw [he, map_sum, Matrix.sum_apply, insertAt, insertAt, overlap_sum_left]
  apply Finset.sum_congr rfl
  intro a _
  rw [overlap_sum_right]
  simp [atom_pair, hL]

end QuantumSwitch.Accuracy.Lower.Frame
