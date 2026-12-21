import Accuracy.Optimal.Sectors.RankOne
import Accuracy.Optimal.Sectors.Rows
import Accuracy.Optimal.Moments.Outside

/-! # Bounding the first row by a joint finite quadrature -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Gaussian

def rowPrice (k h : ℕ) := symDimension (2*k) h * Real.exp (-Real.log 4 * h)

variable [NeZero k] {h : ℕ} (F : RowRule (Data k) m)

theorem row_large (hm : ∀ i : L.labels, L.degree i ≤ m) :
    oversized L k h ≤ rowPrice k (h+1) •
      (∑ j, F.weight j • L.action (boost (F.sample j) (Real.log 4))) := by
  simp only [Layers.action,diag_scale,diag_sum,oversized]
  refine diag_order (fun i => ?_)
  have he : Fintype.card (Data k) = 2*k := by simp [Data,Bit]
  have hg := F.row_bound (hm i) (show 0 < h+1 by omega)
    (show 0 ≤ Real.log 4 by exact Real.log_nonneg (by norm_num))
  rw [Nat.add_sub_cancel,he] at hg
  exact hg

omit [NeZero k] in
theorem frame_mono {M D : CMatrix (L.Space (Data k))} (X : Register) (n : ℕ) (h : M ≤ D) :
    onFrame X n M ≤ onFrame X n D :=
  kron_mono Matrix.PosSemidef.one (kron_mono_left Matrix.PosSemidef.one h)

omit [NeZero k] in
theorem frame_scale (M : CMatrix (L.Space (Data k))) (b : ℝ) (X : Register) (n : ℕ) :
    onFrame X n (b • M) = b • onFrame X n M := by
  rw [onFrame,Matrix.smul_kronecker,liftOp,Matrix.kronecker_smul]
  rfl

omit [NeZero k] in
theorem frame_sum {I : Type} [Fintype I] (M : I → CMatrix (L.Space (Data k)))
    (X : Register) (n : ℕ) :
    onFrame X n (∑ i, M i) = ∑ i, onFrame X n (M i) := by
  ext
  simp [onFrame,liftOp,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]

omit [NeZero k] in
theorem frame_gram (g : CMatrix (Data k)) (X : Register) (n : ℕ) (L : Layers) :
    (onFrame X n (L.action g))ᴴ * onFrame X n (L.action g) = onFrame X n (L.action (gᴴ*g)) := by
  rw [onFrame,lift_adj,← lift_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,L.action_adjoint,L.action_mul]
  rfl

omit [NeZero k] in
theorem rowPrice_nonneg (k h : ℕ) : 0 ≤ rowPrice k h := by
  unfold rowPrice symDimension
  positivity

theorem row_mean {v : Packed L k n X} {B : ℝ} (h : ℕ)
    (hp : ∀ w : Data k → ℂ, weight w = 1 →
      weight (onFrame X n (L.action (tilt w)) *ᵥ v) ≤ B) :
    weight (rowAbove L k n h X *ᵥ v) ≤ rowPrice k (h+1) * B := by
  let d := ∑ i, L.degree i
  have hm (i : L.labels) : L.degree i ≤ d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨G⟩ := rowRule_exists (Data k) d
  have hh := row_project L k n h X
  rw [← energy_gram,show (rowAbove L k n h X)ᴴ = _ from hh.isSelfAdjoint,
    hh.isIdempotentElem.eq]
  refine (energy_mono (frame_mono X n (row_large (h := h) G hm)) v).trans ?_
  rw [frame_scale,energy_scalar,frame_sum,energy_sum]
  apply mul_le_mul_of_nonneg_left _ (rowPrice_nonneg _ _)
  have he (j) : energy (onFrame X n (G.weight j • L.action
      (boost (G.sample j) (Real.log 4)))) v ≤ G.weight j * B := by
    rw [frame_scale,energy_scalar,← tilt_boost (G.unit j),
      ← frame_gram,energy_gram]
    exact mul_le_mul_of_nonneg_left (hp _ (G.unit j)) (G.weight_nonneg j)
  exact (Finset.sum_le_sum fun j _ => he j).trans_eq
    (by rw [← Finset.sum_mul,G.weight_sum,one_mul])

end QuantumSwitch.Accuracy.Optimal.Sectors
