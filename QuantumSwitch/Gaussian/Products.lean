import QuantumSwitch.Gaussian.Pairs
import QuantumSwitch.Haar.Orders

/-! # Frobenius mass, trace and square integrability of the Kraus products -/

open MeasureTheory Matrix Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype K] [Fintype R]

def slice (W : StiefelArray K R) (a : K) (i : R) : K → ℂ := fun c => W (c,i) a

theorem slices_length (W : StiefelArray K R) :
    lengthSq (entries W) = ∑ a, ∑ i, lengthSq (slice W a i) := by
  simp only [lengthSq,entries,slice]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

theorem product_length (W V : StiefelArray K R) :
    lengthSq (entries (productMap W V)) = ∑ a, ∑ i, lengthSq (V *ᵥ slice W a i) := by
  simp only [lengthSq,entries,Fintype.sum_prod_type,productMap,Matrix.of_apply,
    opBlock,Matrix.mul_apply,Matrix.mulVec,dotProduct,slice]
  exact sum_congr rfl fun _ _ => sum_comm

theorem product_length_le (W V : StiefelArray K R) :
    lengthSq (entries (productMap W V)) ≤ lengthSq (entries W) * lengthSq (entries V) := by
  rw [product_length,slices_length W,mul_comm]
  simp_rw [mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun i _ => lengthSq_mv_hs _ _

variable [DecidableEq K] [DecidableEq R]

omit [DecidableEq R] in
theorem iso_length {W : StiefelArray K R} (hw : Wᴴ * W = 1) :
    lengthSq (entries W) = (Fintype.card K : ℝ) := by
  apply Complex.ofReal_injective
  rw [lengthSq_entries,hw,trace_one,Complex.ofReal_natCast]

omit [DecidableEq R] in
theorem product_iso {W V : StiefelArray K R} (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    lengthSq (entries (productMap W V)) = (Fintype.card K : ℝ) := by
  rw [product_length,← iso_length hw,slices_length]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => lengthSq_iso V hv _

theorem product_cap_iso [Nonempty K] {W V : StiefelArray K R}
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) : cap W V ≤ Fintype.card K := by
  have rot (A : StiefelArray K R) (ha : Aᴴ * A = 1) (U : Frame K) :
      (A * U.val)ᴴ * (A * U.val) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,one_mul]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property
  apply cap_le (by positivity)
  intro U
  exact (op_sq_le _).trans_eq (product_iso (rot W hw U.1) (rot V hv U.2))

omit [DecidableEq R] in
theorem order_length [Nonempty K] {W V : StiefelArray K R}
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    lengthSq (entries (order0 W V)) = (Fintype.card R : ℝ)^2 := by
  change lengthSq (factor K R • entries (productMap W V)) = _
  rw [lengthSq_smul,product_iso hw hv,factor_sq,div_mul_cancel₀ _ (by positivity)]

theorem order_sq_lower [Nonempty K] [Nonempty R] {W V : StiefelArray K R}
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) : 1 ≤ ‖order0 W V‖^2 := by
  have h := op_sq_upper (order0 W V)
  rw [order_length hw hv,Fintype.card_prod,Nat.cast_mul,← sq] at h
  exact le_of_mul_le_mul_left (by simpa using h : (Fintype.card R:ℝ)^2*1 ≤ _)
    (by positivity)

abbrev Draw (K R : Type) := (K × R) × K → ℂ

def drawMap (z : Draw K R × Draw K R) := productMap (array z.1) (array z.2)

set_option maxHeartbeats 650000 in
omit [Fintype R] [DecidableEq K] [DecidableEq R] in
theorem drawMap_continuous : Continuous (drawMap (K := K) (R := R)) :=
  (productMap_continuous (K := K) (R := R)).comp ((array_continuous.comp continuous_fst).prodMk
    (array_continuous.comp continuous_snd))

omit [DecidableEq K] in
theorem draw_sq_integrable (K R : Type) [Fintype K] [Fintype R] [DecidableEq R] :
    Integrable (fun z => ‖drawMap z‖^2) (doubles ((K × R) × K)) := by
  have h := lengthSq_integrable ((K × R) × K)
  refine (h.mul_prod h).mono' (drawMap_continuous.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (op_sq_le _).trans (product_length_le _ _)

end QuantumSwitch.Gaussian
