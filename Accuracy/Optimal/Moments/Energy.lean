import Accuracy.Optimal.Moments.Tape
import Accuracy.Optimal.Moments.Potential

/-!
# Propagating operator weights through adaptive prefixes

A bound at a cut is pulled backwards with the live memory weight
unchanged on older records. This keeps the time ordering explicit.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexConjugate MatrixOrder ComplexOrder

section Forms
variable {X Y : Type} [Fintype X] [Fintype Y]

def energy (A : CMatrix X) (u : X → ℂ) : ℝ :=
  (overlap u (A *ᵥ u)).re

theorem energy_one [DecidableEq X] (u : X → ℂ) : energy 1 u = weight u := by
  rw [energy,Matrix.one_mulVec,overlap_self,Complex.ofReal_re]

theorem energy_pull (A : CMatrix Y) (B : Matrix Y X ℂ) (u : X → ℂ) :
    energy A (B *ᵥ u) = energy (Bᴴ * A * B) u := by
  unfold energy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjoint_pair Bᴴ,
    Matrix.conjTranspose_conjTranspose]

theorem energy_mono {A B : CMatrix X} (h : A ≤ B) (u : X → ℂ) :
    energy A u ≤ energy B u := by
  apply sub_nonneg.mp
  have h' : 0 ≤ (overlap u ((B-A) *ᵥ u)).re :=
    (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg u)).1
  rwa [Matrix.sub_mulVec,overlap_sub_right,Complex.sub_re] at h'

theorem sandwich_mono {A B : CMatrix Y} (h : A ≤ B) (W : Matrix Y X ℂ) :
    Wᴴ * A * W ≤ Wᴴ * B * W := by
  rw [Matrix.le_iff]
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using
    (Matrix.le_iff.mp h).conjTranspose_mul_mul_same W

omit [Fintype X] in
theorem sandwich_reindex {Z : Type} [Fintype Z] (f : Z ≃ Y) (J : Matrix Y X ℂ)
    (A : CMatrix Y) :
    Jᴴ * A * J = (J.submatrix f id)ᴴ * A.submatrix f f * J.submatrix f id := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

end Forms

namespace Chain

variable {k q : ℕ} (P : Chain k q)

theorem peel_effect (s : Fin q) (A : CMatrix (Release k)) (B : CMatrix (P.X s.succ)) :
    (power s.succ.val A ⊗ₖ B).submatrix (P.peelAt s) (P.peelAt s) =
      power s.castSucc.val A ⊗ₖ (A ⊗ₖ B) :=
  peel_power (n := s.val) A B

theorem back_lift (s : Fin q) (V : Basis k) (A : CMatrix (Release k))
    (B : CMatrix (P.X s.succ)) :
    (P.lift s V)ᴴ * (power s.succ.val A ⊗ₖ B) * P.lift s V =
      power s.castSucc.val A ⊗ₖ P.back s V A B := by
  rw [sandwich_reindex (P.peelAt s),P.lifted_step,P.peel_effect,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem energy_zero (V : Basis k) (A : CMatrix (Release k)) (B : CMatrix (P.X 0)) :
    energy (power (0 : ℕ) A ⊗ₖ B) (P.state V 0) = energy B P.start := by
  simp [energy,overlap,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,power]
  rfl

theorem energy_bound (V : Basis k) {A : CMatrix (Release k)} (ha : A.PosSemidef)
    (B : (t : Fin (q+1)) → CMatrix (P.X t))
    (h : ∀ s : Fin q, P.back s V A (B s.succ) ≤ B s.castSucc)
    (t : Fin (q+1)) :
    energy (power t.val A ⊗ₖ B t) (P.state V t) ≤ energy (B 0) P.start := by
  induction t using Fin.induction with
  | zero => exact (P.energy_zero V A (B 0)).le
  | succ s ih =>
    rw [P.state_mulVec,energy_pull,P.back_lift]
    exact (energy_mono (kron_mono (power_positive ha) (h s)) _).trans ih

variable {P}

theorem Potential.energy_le {u : Axes k} {V : Basis k} {η R : ℝ}
    (H : P.Potential u V η R) {A : CMatrix (Release k)} {B : CMatrix (Data k)}
    (ha : A.PosSemidef) (hb : ∀ i j : Data k, i.1 = j.1 → B i j = 0)
    (hle : A ≤ u.represent (1 + η • (1 : CMatrix (Data k)) + B))
    (t : Fin (q+1)) :
    energy (power t.val A ⊗ₖ (1 : CMatrix (P.X t))) (P.state V t) ≤ Real.exp (R*η) := by
  have hs (s : Fin q) : P.back s V A (H.value s.succ) ≤ H.value s.castSucc := by
    have h0 : 0 ≤ H.value s.succ := zero_le_one.trans (H.lower _)
    exact (sandwich_mono (kron_mono_left h0.posSemidef hle) _).trans (H.mixed s hb)
  exact (energy_mono (kron_mono (power_positive ha) (H.lower t)) _).trans
    ((P.energy_bound V ha H.value hs t).trans H.start)

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
