import Accuracy.Optimal.Moments.Grow

/-! # One downward step in the pure moment induction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {v : X × H → ℂ} {w D M B : ℝ} {j : ℕ}

theorem Probes.down [NeZero k] (P : Probes k A) (hb : 0 ≤ B) (hi : Initially P.test v B)
    (hu : Pure A v (p+p) M) (hw : mag v ≤ w)
    (hj : k ≤ j) (hd : 2*(32*(j:ℝ)/k) ≤ D)
    (he : Real.exp (64*k-j)*(B*(1024^p*M)) ≤ w^2) :
    Pure A v p (D^p*w) := by
  let f := 32*(j:ℝ)/k
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hf : 1 ≤ f := by
    apply (le_div_iff₀ hk).mpr
    linarith [show (k:ℝ) ≤ j by exact_mod_cast hj]
  have hf₀ : 0 ≤ f := by linarith
  change 2*f ≤ D at hd
  have hD : 1 ≤ D := by linarith
  have hw₀ := (mag_nn _).trans hw
  suffices h : StepBounds A v p w D from h.pure hw hD
  intro Y Z n a b T R hn hT hR ih
  have ha := hT.pos
  have hb' := A.pos hR
  have hw' : w ≤ D^n*w := le_mul_of_one_le_left hw₀ (one_le_pow₀ hD)
  let u := a*(D^n*w)
  have hu₀ : 0 ≤ u := (mag_nn _).trans ih
  have hc : a*w ≤ u := mul_le_mul_of_nonneg_left hw' ha
  have hp (c : ℝ) : Real.exp (64*k-j)*(c^2*(B*(1024^p*M))) ≤ (c*w)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg c)]
  have hz : 2*(f*b)*u ≤ b*a*(D^(n+1)*w) := by
    unfold u
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ b*(a*(D^n*w)) from mul_nonneg hb' hu₀)]
  refine le_trans ?_ hz
  rcases P.bound hR with h|h
  · have e := h.mag_le hj hb' (P.envelope hb hi hu hT (by omega)) (mul_nonneg ha hw₀) (hp a)
    exact e.trans ((mul_le_mul_of_nonneg_left (add_le_add ih hc)
      (mul_nonneg hf₀ hb')).trans_eq (by change f*b*(u+u) = _; ring))
  have hr := hT.push hR
  have e := h.mag_le hj hb' (P.envelope hb hi hu hr hn) (by positivity) (hp (b*a))
  rw [← Matrix.mulVec_mulVec] at e
  have h₁ : b*a*w ≤ f*b*u := calc
    _ = b*(a*w) := by ring
    _ ≤ b*u := mul_le_mul_of_nonneg_left hc hb'
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb' hf) hu₀
  exact reverse_step (mag_nn _) (mul_nonneg hf₀ hb') (by positivity) hu₀ ih h₁
    ((mag_adjoint _ _).trans (mul_le_mul_of_nonneg_left e (mag_nn _)))

end QuantumSwitch.Accuracy.Optimal.Moments
