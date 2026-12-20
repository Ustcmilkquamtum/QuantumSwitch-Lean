import Accuracy.Lower.Rare.Experiment

/-!
# Reading the two logical labels out of a selected amplitude

The same quadratic cost controls projection norms, the observable used
on the public system, and discarding an orthogonal set of private labels.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair Bound weight_prod adjoint_pair)
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {E F X Y : Type} [Fintype E] [Fintype F] [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq X]
    {k r n : ℕ}

def signal (S : Matrix X Y ℂ) (v : E × X → ℂ) (p : E × Y) : ℂ :=
  (Sᴴ *ᵥ fun x => v (p.1,x)) p.2

def cost (S T : Matrix X Y ℂ) : ℝ := 1 + ‖S‖^2 + ‖T‖^2

omit [DecidableEq X] in
theorem cost_pos (S T : Matrix X Y ℂ) : 0 < cost S T := by
  unfold cost
  positivity

omit [DecidableEq X] in
theorem cost_left (S T : Matrix X Y ℂ) : ‖S‖^2 ≤ cost S T := by
  unfold cost
  linarith only [sq_nonneg ‖T‖]

omit [DecidableEq X] in
theorem cost_right (S T : Matrix X Y ℂ) : ‖T‖^2 ≤ cost S T := by
  unfold cost
  linarith only [sq_nonneg ‖S‖]

omit [DecidableEq X] in
theorem signal_weight (S : Matrix X Y ℂ) (v : E × X → ℂ) :
    weight (signal S v) ≤ ‖S‖^2 * weight v := by
  rw [weight_prod,weight_prod v,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (Bound.of_norm S).adjoint (sq_nonneg _) (fun x => v (i,x))

def correlation (S T : Matrix X Y ℂ) (v w : E × X → ℂ) : ℂ :=
  overlap (signal S v) (signal T w)

omit [DecidableEq X] [DecidableEq Y] in
theorem correlation_sum (S T : Matrix X Y ℂ) (v w : E × X → ℂ) :
    correlation S T v w =
      ∑ e, overlap (Sᴴ *ᵥ fun x => v (e,x)) (Tᴴ *ᵥ fun x => w (e,x)) := by
  rw [correlation,overlap,Fintype.sum_prod_type]
  rfl

omit [DecidableEq X] in
theorem correlation_le (S T : Matrix X Y ℂ) (v w : E × X → ℂ) :
    ‖correlation S T v w‖ ≤ cost S T * (weight v + weight w) / 2 := by
  have h1 := (signal_weight S v).trans
    (mul_le_mul_of_nonneg_right (cost_left S T) (weight_nonneg _))
  have h2 := (signal_weight T w).trans
    (mul_le_mul_of_nonneg_right (cost_right S T) (weight_nonneg _))
  have h3 := Frame.overlap_sq (signal S v) (signal T w)
  unfold correlation
  have h4 : ‖overlap (signal S v) (signal T w)‖ ≤
      (weight (signal S v) + weight (signal T w)) / 2 := by
    nlinarith only [h3,weight_nonneg (signal S v),weight_nonneg (signal T w),
      sq_nonneg (weight (signal S v) - weight (signal T w))]
  linarith only [h1,h2,h4]

def observable (S T : Matrix (Pair k) Y ℂ) : CMatrix (View k × Fin k) :=
  (Sᴴ * readout (k := k) (1,both,both))ᴴ * (Tᴴ * readout (k := k) (0,both,both))

theorem observable_bound (S T : Matrix (Pair k) Y ℂ) :
    Bound ((cost S T)^2) (observable S T) := by
  have h1 : Bound (cost S T) (Sᴴ * readout (k := k) (1,both,both)) := by
    simpa only [mul_one] using (readout_bound (k := k) (1,both,both)).comp
      (((Bound.of_norm S).mono (cost_left S T)).adjoint (cost_pos S T).le) (cost_pos S T).le
  have h2 : Bound (cost S T) (Tᴴ * readout (k := k) (0,both,both)) := by
    simpa only [mul_one] using (readout_bound (k := k) (0,both,both)).comp
      (((Bound.of_norm T).mono (cost_right S T)).adjoint (cost_pos S T).le) (cost_pos S T).le
  rw [sq]
  exact h2.comp (h1.adjoint (cost_pos S T).le) (cost_pos S T).le

omit [DecidableEq Y] in
theorem test_correlation (K : E → CMatrix (View k)) (S T : Matrix (Pair k) Y ℂ) :
    Frame.test K (probe 1 both) (probe 0 both) (observable S T) =
      correlation S T (selected K 1) (selected K 0) := by
  rw [Frame.test,correlation_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [observable,← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,readout_piece,readout_piece]
  rfl

theorem Close.interference [NeZero k] {ε : ℝ} {K : E → CMatrix (View k)}
    {L : F → CMatrix (View k)} (h : Close K L ε) (S T : Matrix (Pair k) Y ℂ) :
    ‖correlation S T (selected K 1) (selected K 0) -
      correlation S T (selected L 1) (selected L 0)‖ ≤ cost S T * (4*ε) := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,he⟩ := h
  rw [← test_correlation,← test_correlation]
  exact Frame.test_scaled he hΦ hΨ (probe_weight _ _) (probe_weight _ _)
    (probe_orthogonal (by decide : (1:Bit) ≠ 0) _ _) (cost_pos S T) (observable_bound S T)

end QuantumSwitch.Accuracy.Lower.Rare
