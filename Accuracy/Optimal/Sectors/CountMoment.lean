import Accuracy.Optimal.Sectors.Count
import Accuracy.Optimal.Moments.Initialize

/-! # Mean exponential occupation in the common Haar representation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open MeasureTheory

def number (u : Axes k) (L : Layers) (n : ℕ) (X : Register) : CMatrix (X × Cloud L k n) :=
  liftOp X (occupation ((mix u L n).side false))

def onTape (L : Layers) (X : Register) (B : CMatrix (Tape k n)) : CMatrix (X × Cloud L k n) :=
  liftOp X (liftOp (.of (L.Space (Data k))) B)

variable (u : Axes k) (L : Layers) (n : ℕ) (X : Register)

theorem number_read (f : ℝ → ℝ) :
    cfc f (number u L n X) = onTape L X (cfc f (occupation (u.rep n))) := by
  let D := fun s : Finset (Fin n) => (u.cut s)ᴴ * u.cut s
  let B : Register := .of (L.Space (Data k))
  have hh : (number u L n X).IsHermitian := by
    show (liftOp X _)ᴴ = _
    rw [lift_adj,(count_self _).eq]
    rfl
  have hd (s : Finset (Fin n)) :
      onTape L X (D s) * number u L n X = (s.card:ℝ) • onTape L X (D s) := by
    change liftOp X (liftOp B (D s)) * liftOp X (liftOp B (occupation (u.rep n))) = _
    rw [← lift_mul,← lift_mul]
    have he : D s * occupation (u.rep n) = (s.card:ℝ) • D s := count_piece u s
    rw [he]
    simp only [liftOp,onTape,Matrix.kronecker_smul]
  have hi : ∑ s, onTape L X (D s) = 1 := by
    unfold onTape
    rw [← lift_sum,← lift_sum]
    change liftOp X (liftOp B (∑ s : Finset (Fin n), (u.cut s)ᴴ * u.cut s)) = _
    rw [count_total,lift_one,lift_one]
  rw [cfc_read hh (fun s : Finset (Fin n) => (s.card:ℝ)) _ hd hi,
    cfc_read (count_self _) (fun s : Finset (Fin n) => (s.card:ℝ)) D (count_piece u) (count_total u n)]
  unfold onTape
  rw [lift_sum,lift_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [liftOp,Matrix.kronecker_smul]

theorem number_exp (t : ℝ) :
    cfc (fun x : ℝ => Real.exp (t*x)) (number u L n X) = onTape L X (u.shade n t) := by
  rw [number_read,count_exp]

variable {L n X} [NeZero k] {a : L.Rows (Data k)} {v : Packed L k n X}
  {f : FrameFn k n X}

theorem number_mean (h : Tracks a f v) (t : ℝ) :
    energy (cfc (fun x : ℝ => Real.exp (t*x)) (number u L n X)) v =
      ∫ V, energy (u.shade n t ⊗ₖ (1 : CMatrix X)) (f V) ∂unitaryHaarMeasure := by
  have he : (onTape L X (u.shade n (t/2)))ᴴ * onTape L X (u.shade n (t/2)) =
      onTape L X (u.shade n t) := by
    unfold onTape
    rw [lift_adj,← lift_mul,lift_adj,← lift_mul,u.shade_adj,u.shade_add,add_halves]
  rw [number_exp,← he,energy_gram]
  change weight (liftOp X ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n (t/2)) *ᵥ v) = _
  rw [← (h.records (u.shade n (t/2))).size,sizeField]
  apply integral_congr_ae
  filter_upwards with V
  rw [recordAction,perform,← energy_gram,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,u.shade_adj,u.shade_add,add_halves,
    Matrix.conjTranspose_one,Matrix.one_mul]

theorem number_bound {P : Chain k q} {i : Fin (q+1)}
    {w : Packed L k i.val (P.X i)} (h : Tracks a (P.fieldAt i) w)
    (hp : P.Controlled A) (ht : 0 < t) (hb : Real.exp t - 1 ≤ 1/A) :
    energy (cfc (fun x : ℝ => Real.exp (t*x)) (number u L i.val (P.X i))) w ≤
      Real.exp (A*k*load q k*(Real.exp t-1)) := by
  rw [number_mean u h]
  have hi := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hn (V) := hp.count u V hi hb i
  let B := u.shade i.val (t/2) ⊗ₖ (1 : CMatrix (P.X i))
  have he : Bᴴ * B = u.shade i.val t ⊗ₖ (1 : CMatrix (P.X i)) := by
    simp only [B,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      u.shade_adj,u.shade_add,add_halves,Matrix.conjTranspose_one,Matrix.one_mul]
  rw [← he]
  simp only [energy_gram]
  exact mean_weight_le _ fun V => by rw [← energy_gram,he]; exact hn V


end QuantumSwitch.Accuracy.Optimal.Sectors
