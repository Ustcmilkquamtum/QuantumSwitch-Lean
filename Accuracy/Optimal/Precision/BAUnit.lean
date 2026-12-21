import Accuracy.Optimal.Precision.Segments
import Accuracy.Optimal.Precision.Reduction

/-! # A common unit for the positive tests of the BA action -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

set_option maxHeartbeats 800000

def testUnit (k q : ℕ) := (k:ℝ)^4 * scale k q
def listUnit (k q : ℕ) := (q:ℝ)*k*load q k
def blockSize (k q : ℕ) := (k:ℝ)^2+2*k*load q k
def offPrice (M N : ℝ) := 4*(M+2*N)
def refPrice (H M N Y : ℝ) := 2*(2*(2*(H*offPrice M N+1)+2*N)+Y)
def partialPrice (M N Y : ℝ) := 2*(2*(2*offPrice M N+2*N)+2*Y)
def completePrice (U L N : ℝ) := 2*(4*(U+L)+2*N)
def testPrice (H U L M N Y : ℝ) :=
  2*(completePrice U L N + partialPrice M N Y) + refPrice H M N Y

variable {q k : ℕ}

theorem slot_card (I : Finset (Fin q)) : (I.card:ℝ) ≤ q :=
  Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

theorem Segments.total_size (A : Segments q k) :
    (∑ i, ((A.chunk i).card:ℝ)) = q := by
  simpa using A.total (fun _ => 1)

theorem Segments.block_le (A : Segments q k) (i : Fin k) :
    (k:ℝ)^2+(A.chunk i).card ≤ blockSize k q :=
  add_le_add le_rfl (A.limit i)

theorem Segments.before_le (A : Segments q k) (i : Fin k) (t : Fin q) (h : t ∈ A.chunk i) :
    A.prior i ⊆ Finset.Iic t := fun _ hi =>
  Finset.mem_Iic.mpr (Finset.mem_Iio.mp (A.before i t h hi)).le

theorem Segments.constant_sum (A : Segments q k) (x : ℝ) :
    (∑ i, ∑ _ ∈ A.chunk i, x) = q*x := by
  rw [A.total]
  simp

section Scalar

variable (h : SlotScale q k)

include h

theorem test_q : (q:ℝ)^2 ≤ testUnit k q := by
  rw [testUnit,scale,h.amount,mul_pow,← pow_mul,show 2*2=4 by decide]
  have hL := h.pos_load
  exact mul_le_mul_of_nonneg_left
    (le_trans (le_mul_of_one_le_left (sq_nonneg _) h.base)
      (le_add_of_nonneg_left (by positivity))) (by positivity)

theorem test_one : 1 ≤ testUnit k q := (one_le_pow₀ h.slots).trans (test_q h)

theorem test_y : (q:ℝ)*(k*load q k)^2 ≤ testUnit k q := by
  rw [testUnit,scale,h.amount]
  have hk := h.pos
  have hL := h.pos_load
  calc
    _ = (k:ℝ)^4*load q k^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem test_block : blockSize k q * listUnit k q ≤ 2*testUnit k q := by
  unfold blockSize listUnit testUnit scale
  rw [h.amount]
  have he : 0 ≤ (k:ℝ)^5 * load q k^2 := by positivity
  linarith only [he]

theorem test_block_nn : 0 ≤ blockSize k q := by
  have hL := h.pos_load
  unfold blockSize
  positivity

theorem total_off_eq (M N : ℝ) :
    4*(M*q*k*load q k + 2*q*(N*q/k)) = offPrice M N * listUnit k q := by
  have hk := h.pos
  rw [offPrice,listUnit,h.amount]
  field_simp

theorem previous_rate (U L : ℝ) (hU : 1 ≤ U) (hL : 1 ≤ L) :
    (k:ℝ) * (2*(blockSize k q*(U*(k:ℝ)^2*load q k^2) +
      blockSize k q*(L*(k:ℝ)^2*load q k^2))) ≤
      (4*(U+L)) * testUnit k q := by
  calc
    _ = 2*(U+L)*(blockSize k q * listUnit k q) := by rw [listUnit,h.amount]; ring
    _ ≤ 2*(U+L)*(2*testUnit k q) :=
      mul_le_mul_of_nonneg_left (test_block h) (by positivity)
    _ = _ := by ring

end Scalar

end QuantumSwitch.Accuracy.Optimal.Precision
