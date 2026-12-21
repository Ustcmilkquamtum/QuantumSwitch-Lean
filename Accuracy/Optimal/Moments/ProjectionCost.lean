import Accuracy.Optimal.Moments.PayRead

/-! # The matched word is the compression of its measured symbol -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

omit [NeZero k] in
theorem read_linear (u : Axes k) (L : Layers) (n : ℕ) (X : Register) (c e : Bit)
    (x : Sample k) :
    (liftOp X (meter L n x))ᴴ * (liftOp X (shot u L n c e x) * liftOp X (meter L n x)) =
      rawMoment (mix u L n) c e 0 1 (gauge L k n) (fun _ => (1 : CMatrix X)) (collectiveK x) := by
  rw [lift_adj,← lift_mul,← lift_mul,shot,← (meter_comm u L n c e x).eq,← Matrix.mul_assoc,
    meter_square,((gauge_law u L n).lamp c e (collectiveK x)).eq,rawMoment,dressed,
    pow_zero,pow_one,Matrix.one_mul]
  rfl

omit [NeZero k] in
theorem linear_mean (u : Axes k) (L : Layers) (n : ℕ) (X : Register) (hne : c ≠ e) :
    moment (mix u L n) c e 0 1 (gauge L k n) (fun _ => (1 : CMatrix X)) =
      liftOp X ((mix u L n).paired c e) := by
  have hh : moment (mix u L n) c e 0 0 (gauge L k n) (fun _ => (1 : CMatrix X)) = 1 := by
    have he : rawMoment (mix u L n) c e 0 0 (gauge L k n) (fun _ => (1 : CMatrix X))
        ∘ collectiveK = viewGram L k n X := by
      funext x
      simp only [Function.comp_apply,rawMoment,dressed,pow_zero,Matrix.one_mul]
      rfl
    rw [moment,MeanK,he]
    exact (visible_law L k n X).total.mean
  have hu := moment_step (gauge_law u L n) (bare c X) hne 0 0
  simpa only [Nat.cast_zero,zero_smul,zero_add,hh,Matrix.one_mul] using hu

omit [NeZero k] in
theorem compress_pair (u : Axes k) (hne : c ≠ e) (v w : Packed L k n X) :
    let f := fun x => (overlap (observed w x)
      (liftOp X (shot u L n c e x) *ᵥ observed v x)).re
    Integrable f (standard (Data k × Data k)) ∧
      (∫ x, f x ∂standard (Data k × Data k)) =
        (overlap w (liftOp X ((mix u L n).paired c e) *ᵥ v)).re := by
  let U := rawMoment (mix u L n) c e 0 1 (gauge L k n) (fun _ => (1 : CMatrix X))
  have hh : PolyK U := poly_raw _ _ _ _ (PolyK.const _) (gauge_law u L n).poly
  have hx : Expect (U ∘ collectiveK) (liftOp X ((mix u L n).paired c e)) :=
    ⟨hh.int,linear_mean u L n X hne⟩
  have he (x : Sample k) : overlap (observed w x)
      (liftOp X (shot u L n c e x) *ᵥ observed v x) = overlap w ((U ∘ collectiveK) x *ᵥ v) := by
    rw [Function.comp_apply,show U (collectiveK x) = _ from (read_linear u L n X c e x).symm,
      ← Matrix.mulVec_mulVec,adjoint_pair (liftOp X (meter L n x))ᴴ,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec]
    rfl
  simp only [he]
  exact hx.pair w v

end QuantumSwitch.Accuracy.Optimal.Moments
