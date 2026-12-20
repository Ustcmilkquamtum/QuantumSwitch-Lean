import Accuracy.Score.Jet

/-!
# Centering the reference system

Removal of the trace part is self-adjoint in the trace pairing. Thus
centering the response on R inserts exactly Bᵢⱼ in the original score.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I A B C : Type} [Fintype I] [DecidableEq I]
  {x : Raw I} {f : Raw I → Matrix A B ℂ} {d : I → I → Matrix A B ℂ}

def scalar [Fintype A] [DecidableEq A] (M : CMatrix A) : CMatrix A :=
  (M.trace / Fintype.card A) • (1 : CMatrix A)

def center [Fintype A] [DecidableEq A] (M : CMatrix A) : CMatrix A :=
  M - scalar M

theorem center_smul [Fintype A] [DecidableEq A] (z : ℂ) (M : CMatrix A) :
    center (z • M) = z • center M := by
  rw [center, center, scalar, scalar, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul,
    mul_div_assoc]

theorem center_dual [Fintype A] [DecidableEq A] (M N : CMatrix A) :
    (center M * N).trace = (M * center N).trace := by
  rw [center, center, scalar, scalar, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem Jet.left [Fintype A] (M : Matrix C A ℂ) (hf : Jet x f d) :
    Jet x (fun y => M * f y) (fun i j => M * d i j) := by
  simpa using (Jet.const x M).mul hf

theorem Jet.right [Fintype B] (M : Matrix B C ℂ) (hf : Jet x f d) :
    Jet x (fun y => f y * M) (fun i j => d i j * M) := by
  simpa using hf.mul (Jet.const x M)

theorem Jet.spectator (M : CMatrix C) (hf : Jet x f d) :
    Jet x (fun y => M ⊗ₖ f y) (fun i j => M ⊗ₖ d i j) := by
  simpa using (Jet.const x M).kron hf

theorem Jet.scalar [Fintype A] [DecidableEq A] {F : Raw I → CMatrix A} {D : I → I → CMatrix A}
    (hF : Jet x F D) : Jet x (fun y => scalar (F y)) (fun i j => scalar (D i j)) where
  smooth a b := by
    simp only [Score.scalar, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      div_eq_mul_inv]
    exact ((ContDiff.sum fun t _ => hF.smooth t t).mul contDiff_const).mul contDiff_const
  diff i j a b := by
    have he (M : CMatrix A) : Score.scalar M a b =
        ((Fintype.card A : ℂ)⁻¹ * (1 : CMatrix A) a b) * ∑ t, M t t := by
      rw [Score.scalar, Matrix.smul_apply, smul_eq_mul, Matrix.trace]
      simp only [Matrix.diag_apply]
      ring
    simp only [he]
    have ht : ContDiff ℝ 1 (fun y => ∑ t, F y t t) := ContDiff.sum fun t _ => hF.smooth t t
    rw [wir_const_mul _ _ (ht.differentiable (by simp) x),
      wir_sum _ _ (F := fun t y => F y t t)
        (fun t _ => (hF.smooth t t).differentiable (by simp) _)]
    simp only [hF.diff, ← Finset.mul_sum]
    ring

theorem Jet.center [Fintype A] [DecidableEq A] {F : Raw I → CMatrix A} {D : I → I → CMatrix A}
    (hF : Jet x F D) : Jet x (fun y => center (F y)) (fun i j => center (D i j)) :=
  hF.sub hF.scalar

theorem Jet.score_eq [Nonempty I] {R : Response I} {D : I → I → CMatrix I}
    (hR : Jet x R D) :
    score R x = (∑ i, ∑ j, D i j j i).re / Fintype.card I := by
  have he : divergence R x = (σ I : ℂ) * ∑ i, ∑ j, D i j j i := by
    rw [divergence, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, hR.diff]
  rw [score, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have := σ_pos I
  field_simp

theorem score_sub {R S : Response I} (hR : Smooth R) (hS : Smooth S) (x : Raw I) :
    score (fun y => R y - S y) x = score R x - score S x := by
  have he : divergence (fun y => R y - S y) x = divergence R x - divergence S x := by
    simp only [divergence, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact wir_sub _ ((hR _ _).differentiable (by simp) x)
      ((hS _ _).differentiable (by simp) x)
  rw [score, score, score, he, Complex.sub_re, sub_div]

theorem compare [Nonempty I] {R S : Response I} (hR : Smooth R) (hS : Smooth S)
    {δ a b : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, ‖scaled x‖ ≤ 1/2 → traceNorm (R x - S x) ≤ δ)
    (hr : ∀ x, ‖scaled x‖ ≤ 1/2 → a ≤ score R x)
    (hs : ∀ x, ‖scaled x‖ ≤ 1/2 → score S x ≤ b) :
    a ≤ b + 1024 * δ := by
  have he : a - b ≤ 1024 * δ := by
    refine score_bound (R := fun y => R y - S y)
      (fun i j => (hR i j).sub (hS i j)) hd h ?_
    intro x hx
    rw [score_sub hR hS]
    exact sub_le_sub (hr x hx) (hs x hx)
  linarith

end QuantumSwitch.Accuracy.Score
