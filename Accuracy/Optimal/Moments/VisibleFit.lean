import Accuracy.Optimal.Moments.PayRead

/-! # One envelope for the full readout and the discarded part -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {ξ : Packed L k q X} {u : Axes k}

structure VisibleFit (ℓ B : ℝ) (ξ : Packed L k q X) : Prop where
  start : mag ξ ≤ 1
  envelope : ∀ G, Tested ℓ G → mag (((visible L k q X).act G⁻¹)ᴴ *ᵥ ξ) ≤ B

omit [NeZero k] in
theorem Ready.fit (h : Ready (mix u L q) ℓ A ξ) : VisibleFit ℓ (Real.exp (A*k)) ξ where
  start := h.norm
  envelope G hG := h.initial _ (Or.inr ⟨G,hG,rfl⟩)

omit [NeZero k] in
theorem stow_visible (R : CMatrix (Tape k q)) (G : CMatrix (Data k)) :
    Commute (stow X (L.Space (Data k)) R) (((visible L k q X).act G)ᴴ) := by
  rw [WordAct.adj]
  change Commute _ (liftOp X (L.action Gᴴ ⊗ₖ (1 : CMatrix (Tape k q))))
  unfold Commute SemiconjBy stow
  rw [← lift_mul,← lift_mul,(separated _ _).eq]

omit [NeZero k] in
theorem VisibleFit.filter (h : VisibleFit ℓ B ξ) {R : CMatrix (Tape k q)} (hr : Bound 1 R) :
    VisibleFit ℓ B (stow X (L.Space (Data k)) R *ᵥ ξ) := by
  have hm (w : Packed L k q X) : mag (stow X (L.Space (Data k)) R *ᵥ w) ≤ mag w :=
    Real.sqrt_le_sqrt ((stow_bound hr w).trans_eq (one_mul _))
  refine ⟨(hm _).trans h.start,?_⟩
  intro G hG
  rw [Matrix.mulVec_mulVec,← (stow_visible R G⁻¹).eq,← Matrix.mulVec_mulVec]
  exact (hm _).trans (h.envelope _ hG)

omit [NeZero k] in
theorem VisibleFit.paid (h : VisibleFit ℓ B ξ) (hb : 1 ≤ B) (hl : 1 ≤ ℓ) (p : Panel k ℓ) (t : ℝ) :
    Integrable (fun x => p.cover t x * readWeight ξ x) (standard (Data k × Data k)) ∧
      (∫ x, p.cover t x * readWeight ξ x ∂standard (Data k × Data k)) ≤
        (8*ℓ)^2 * (2*t^2*weight ξ+8*Real.exp (-t)*(overhead k * B)) := by
  apply p.paid hl t ξ
  · exact (mag_square_le _ h.start).trans (by simpa)
  intro G hG
  rw [energy,adjoint_pair]
  refine (Complex.re_le_norm _).trans ((mag_overlap _ _).trans ?_)
  exact (mul_le_mul (h.envelope _ hG) h.start (mag_nn _) (zero_le_one.trans hb)).trans_eq
    (mul_one _)

omit [NeZero k] in
theorem leftover_observed (R : CMatrix (Tape k q)) (ξ : Packed L k q X) (x : Sample k) :
    leftover R (observed ξ x) = observed (L := L) (leftover R ξ) x := by
  rw [leftover,observed,observed,leftover,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    stow,meter,← lift_mul,← lift_mul,(separated _ _).eq]

end QuantumSwitch.Accuracy.Optimal.Moments
