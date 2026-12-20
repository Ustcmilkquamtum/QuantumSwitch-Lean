import QuantumSwitch.Gaussian.NetMean

/-! # The single input net in the proof of the product Gram estimate -/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I : Type} [Fintype I] [DecidableEq I]

theorem row_exponential {v : Vec I} (hv : ‖v‖ = 1) :
    Integrable (fun x => exp ((1/2) * ‖action (array x) v‖^2)) (standard (I × I)) ∧
    (∫ x, exp ((1/2) * ‖action (array x) v‖^2) ∂standard (I × I)) = 2^Fintype.card I := by
  have he : (∫ x, exp ((1/2) * lengthSq x) ∂standard I) = 2^Fintype.card I := by
    rw [length_mgf (by norm_num),show ((1 - 1/2)⁻¹ : ℝ) = 2 by norm_num]
  have hi : Integrable (fun x => exp ((1/2) * lengthSq x)) (standard I) := by
    by_contra h
    rw [integral_undef h] at he
    exact (by positivity : 0 < (2:ℝ)^Fintype.card I).ne he
  have ha := rows I v.ofLp (unit_length hv)
  have h (x : I × I → ℂ) :
      ‖action (array x) v‖^2 = lengthSq (fun i => ∑ j, x (i,j) * v.ofLp j) := by
    rw [lengthSq_norm]
    rfl
  simp_rw [h]
  exact ⟨ha.integrable_comp_of_integrable hi,(pull_integral ha hi.aestronglyMeasurable).trans he⟩

variable [Nonempty I]

/-- A single radius-1/2 net witnesses at least half the operator norm. -/
theorem half_net {s : Finset (Vec I)} (hs : SphereNet 2 s) (A : Matrix I I ℂ) :
    ∃ v ∈ s, ‖A‖ ≤ 2 * ‖action A v‖ := by
  let i := Classical.arbitrary I
  obtain ⟨u,hu,_⟩ := hs.cover (EuclideanSpace.single i (1:ℂ)) (by simp)
  obtain ⟨v,hv,hm⟩ := exists_max_image s (fun y => ‖action A y‖) ⟨u,hu⟩
  have hb : ‖A‖ ≤ ‖action A v‖ + ‖A‖ * (↑(2:ℕ) : ℝ)⁻¹ :=
    hs.upper (action A) (norm_nonneg _) hm
  norm_num at hb
  exact ⟨v,hv,by linarith⟩

/-- The cost is 5^(2r) from packing in real dimension 2r, times
2^r for the exponential moment at each fixed vector. -/
theorem single_net_mgf (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Integrable (fun x => exp (‖array x‖^2 / 8)) (standard (I × I)) ∧
    (∫ x, exp (‖array x‖^2 / 8) ∂standard (I × I)) ≤
      5^(2*Fintype.card I) * 2^Fintype.card I := by
  obtain ⟨s,hs⟩ := sphere_net I (by decide : 0 < 2)
  have hi := integrable_finsetSum s fun v hv => (row_exponential (hs.unit v hv)).1
  have h (x : I × I → ℂ) : exp (‖array x‖^2 / 8) ≤
      ∑ v ∈ s, exp ((1/2) * ‖action (array x) v‖^2) := by
    obtain ⟨v,hv,hm⟩ := half_net hs (array x)
    refine le_trans ?_ (single_le_sum (f := fun y => exp ((1/2) * ‖action (array x) y‖^2))
      (fun _ _ => (exp_pos _).le) hv)
    exact exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hm 2])
  have hf : Integrable (fun x => exp (‖array x‖^2 / 8)) (standard (I × I)) := by
    refine hi.mono' ((array_continuous.norm.pow 2).div_const 8).rexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact h x
  refine ⟨hf,(integral_mono hf hi h).trans ?_⟩
  rw [integral_finsetSum s (fun v hv => (row_exponential (hs.unit v hv)).1)]
  rw [sum_congr rfl (fun v hv => (row_exponential (hs.unit v hv)).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.size) (by positivity)

theorem half_net_cost (r : ℕ) : (5:ℝ)^(2*r) * 2^r ≤ exp (4*r) := by
  rw [pow_mul,← mul_pow,mul_comm (4:ℝ),exp_nat_mul]
  have he : 5^2 * 2 ≤ exp (4:ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact pow_le_pow_left₀ (by norm_num) he r

end QuantumSwitch.Gaussian
