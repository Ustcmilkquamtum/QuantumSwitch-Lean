import Accuracy.Optimal.Moments.Envelope

/-! # Growth of a bounded product from its successive suffixes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {v : X × H → ℂ} {w D : ℝ}

def StepBounds (A : Alphabet H) (v : X × H → ℂ) (p : ℕ) (w D : ℝ) : Prop :=
  ∀ {Y Z : Register} {n : ℕ} {a b : ℝ} {T : Op H Y X} {R : Op H Z Y},
    n+1 ≤ p → Product A n a T → A.atom b R →
    mag (T *ᵥ v) ≤ a*(D^n*w) → mag (R *ᵥ T *ᵥ v) ≤ b*a*(D^(n+1)*w)

theorem StepBounds.pure (h : StepBounds A v p w D) (hw : mag v ≤ w) (hd : 1 ≤ D) :
    Pure A v p (D^p*w) := by
  have hw' := (mag_nn _).trans hw
  have hd' := zero_le_one.trans hd
  have all (m : ℕ) {Y : Register} {a : ℝ} {T : Op H Y X} (ht : Product A m a T)
      (hm : m ≤ p) : mag (T *ᵥ v) ≤ a*(D^m*w) := by
    induction ht with
    | id => simpa using hw
    | out ht L hb hL ih =>
      rw [← Matrix.mulVec_mulVec,mul_assoc]
      exact (mag_bound _ hb hL.tensor_right).trans (mul_le_mul_of_nonneg_left (ih hm) hb)
    | push ht hR ih =>
      rw [← Matrix.mulVec_mulVec]
      exact h hm ht hR (ih (by omega))
    | plus _ _ ih ig =>
      rw [Matrix.add_mulVec,add_mul]
      exact (mag_add _ _).trans (add_le_add (ih hm) (ig hm))
    | scale _ z ih =>
      rw [Matrix.smul_mulVec,mag_scale,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hm) (norm_nonneg _)
    | enlarge _ he ih =>
      exact (ih hm).trans (mul_le_mul_of_nonneg_right he (by positivity))
    | pad ht ih =>
      apply (ih (by omega)).trans
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hd (by omega)) hw') ht.pos
  constructor
  intro Y a T hT
  exact all _ hT le_rfl

theorem Probes.crude_pure (P : Probes k A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {X : Register} (v : X × H → ℂ) (p : ℕ) (w : ℝ),
      mag v ≤ w → Pure A v p (M^p*w) := by
  obtain ⟨M,hm,h⟩ := P.crude
  refine ⟨M,hm,?_⟩
  intro X v p w hw
  refine StepBounds.pure ?_ hw hm
  intro Y Z n a b T R _ _ hR ih
  have hb := mul_nonneg (A.pos hR) (zero_le_one.trans hm)
  exact (mag_bound _ hb (h hR)).trans ((mul_le_mul_of_nonneg_left ih hb).trans_eq
    (by rw [pow_succ]; ring))

theorem reverse_step {x y f u v : ℝ} (_hx : 0 ≤ x) (hf : 0 ≤ f)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hy : y ≤ u) (he : v ≤ f*u)
    (h : x^2 ≤ y*(f*(x+v))) : x ≤ 2*f*u := by
  by_contra! hh
  have hx' : 0 < x := by linarith
  have h₁ := h.trans (mul_le_mul_of_nonneg_right hy (by positivity))
  have h₂ := mul_lt_mul_of_pos_right hh hx'
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left (le_trans he
    (show f*u ≤ x by linarith)) (mul_nonneg hf hu)]

end QuantumSwitch.Accuracy.Optimal.Moments
