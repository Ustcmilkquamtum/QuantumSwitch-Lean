import Accuracy.Lower.Rare.Readout

/-!
# Comparing sectors in a common purification

An untouched two-valued reference tag distinguishes the two inputs.
The comparison row is scaled by 1/√2, so it remains contractive for
every attenuation in the unit interval.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (bell bell_sq bell_norm_sq Pair Bound weight_prod
  weight_scale weight_add_le runVec)

variable {k : ℕ} {E : Type}

abbrev Tagged (k : ℕ) := View k × Bool × Fin k

def tagged (b : Bit) (S T : Mask) (z : Tagged k) : ℂ :=
  bell 2 * probe b (if z.2.1 then T else S) (z.1,z.2.2)

def tagPart (v : Tagged k → ℂ) (t : Bool) (z : View k × Fin k) := v (z.1,t,z.2)

theorem tag_parts (v : Tagged k → ℂ) :
    weight v = weight (tagPart v false) + weight (tagPart v true) := by
  simp only [weight,Fintype.sum_prod_type,tagPart,Fintype.sum_bool,Finset.sum_add_distrib]
  ring

theorem tagged_weight [NeZero k] (b : Bit) (S T : Mask) : weight (tagged (k := k) b S T) = 1 := by
  rw [tag_parts]
  change weight (bell 2 • probe (k := k) b S) + weight (bell 2 • probe (k := k) b T) = _
  rw [weight_scale,weight_scale,probe_weight,probe_weight,bell_norm_sq]
  norm_num

def tagReadout (d : Address) (t : Bool) : Matrix (Pair k) (Tagged k) ℂ :=
  Matrix.of fun i z => if (display d i.2,t,i.1) = z then 1 else 0

theorem tag_read (d : Address) (t : Bool) (v : Tagged k → ℂ) :
    tagReadout d t *ᵥ v = readout d *ᵥ tagPart v t := by
  funext ⟨u,i⟩
  rw [readout_apply,Matrix.mulVec,dotProduct,Finset.sum_eq_single (display d i,t,u)]
  · rw [tagReadout,Matrix.of_apply,ite_eq_left rfl,one_mul]
    rfl
  · intro z _ hz
    rw [tagReadout,Matrix.of_apply,ite_eq_right (Ne.symm hz),zero_mul]
  · simp

def tagCompare (d e : Address) (z : ℂ) : Matrix (Pair k) (Tagged k) ℂ :=
  bell 2 • (tagReadout d false - z • tagReadout e true)

theorem tag_bound (d e : Address) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Bound 1 (tagCompare (k := k) d e z) := by
  intro v
  rw [tagCompare,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    tag_read,tag_read,weight_scale,bell_norm_sq,tag_parts,one_mul]
  have hm (u : Pair k → ℂ) : weight (-(z • u)) ≤ weight u := by
    rw [← neg_smul,weight_scale,norm_neg]
    exact mul_le_of_le_one_left (weight_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have he (s : Address) (t : Bool) := readout_bound s (tagPart v t)
  simp only [one_mul] at he
  rw [sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (weight_add_le _ _) (by positivity)).trans ?_
  norm_num
  linarith only [he d false,he e true,hm (readout e *ᵥ tagPart v true)]

theorem tag_run (K : E → CMatrix (View k)) (b : Bit) (S T : Mask) (a : E) (t : Bool) :
    tagPart (runVec K (tagged b S T) a) t =
      bell 2 • runVec K (probe b (if t then T else S)) a := by
  funext ⟨y,u⟩
  have aux {R : Type} [Fintype R] [DecidableEq R] (v : View k × R → ℂ) (r : R) :
      runVec K v a (y,r) = ∑ i, K a y i * v (i,r) := by
    rw [runVec,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_zero,ite_mul,
      zero_mul,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [tagPart,Pi.smul_apply,smul_eq_mul,aux,aux,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tag_value (K : E → CMatrix (View k)) (b : Bit) (S J : Mask) (a : E) (z : ℂ) :
    tagCompare (b,S,J) (b,J,J) z *ᵥ runVec K (tagged b S J) a =
      (bell 2 * bell 2) •
        (fun t => (sectorVec K b S J - z • sectorVec K b J J) (a,t)) := by
  rw [tagCompare,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,tag_read,
    tag_read,tag_run,tag_run,Matrix.mulVec_smul,Matrix.mulVec_smul,readout_piece,readout_piece]
  funext t
  simp [sectorVec]
  ring

variable [Fintype E] {F H : Type} [Fintype F] [Fintype H]

theorem compare_weight (K : E → CMatrix (View k)) (b : Bit) (S J : Mask) (z : ℂ) :
    let L := tagCompare (k := k) (b,S,J) (b,J,J) z
    (Frame.test K (tagged b S J) (tagged b S J) (Lᴴ * L)).re =
      (1/4 : ℝ) * weight (sectorVec K b S J - z • sectorVec K b J J) := by
  intro L
  unfold L
  rw [Frame.test_weight,Complex.ofReal_re,weight_prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [tag_value,weight_scale,norm_mul,mul_pow,bell_norm_sq]
  norm_num

theorem Close.sector_error [NeZero k] {K : H → CMatrix (View k)} {A : Branches k E}
    {B : Branches k F} {P : Probability} {ε : ℝ} (h : Close K (ideal A B P) ε)
    (b : Bit) {S J : Mask} (ha : allows S J) :
    weight (sectorVec K b S J - (P.attenuation S J : ℂ) • sectorVec K b J J) ≤ 4 * ε := by
  obtain ⟨Φ,Ψ,hΦ,hΨ,he⟩ := h
  have hz : ‖(P.attenuation S J : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.attenuation_range S J).1]
    exact (P.attenuation_range S J).2
  have ht := Frame.test_effect he hΦ hΨ (tagged_weight b S J)
    (tag_bound (b,S,J) (b,J,J) hz)
  rw [compare_weight,compare_weight,ideal_attenuated A B P b ha,sub_self,weight_zero] at ht
  linarith only [ht]

end QuantumSwitch.Accuracy.Lower.Rare
