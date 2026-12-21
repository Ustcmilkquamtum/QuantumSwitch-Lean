import Accuracy.Optimal.Shared.Calibration.Correct

/-! # Combining both corrections and setting the first orientation to the identity -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} [NeZero n] {c δ : ℝ} {p : Orient (Pair k) n}
  {P : Cuts k n} {t : Fin n → ℂ}

def codeBound (c : ℝ) (n : ℕ) := max (3+3*budget n) (firstCost c n + lastCost c n)

theorem codeBound_ge : 3 ≤ codeBound c n :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) budget_pos.le)).trans (le_max_left _ _)

theorem receive_exact {C : Fin n → CMatrix (Pair k)} (h : receive p C = 1) :
    ∑ a, (p a).valᴴ * C a = (n:ℂ) • (1 : CMatrix (Pair k)) := by
  have hi : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he := congrArg (fun A => (n:ℝ) • A) h
  change (n:ℝ) • ((n:ℝ)⁻¹ • ∑ a, (p a).valᴴ * C a) = (n:ℝ) • 1 at he
  rw [smul_inv_smul₀ hi] at he
  simpa only [Nat.cast_smul_eq_nsmul] using he

theorem corrected [NeZero k] (hc : 0 < c) (hr : Robust (2*c) p)
    (hp : SpreadOut ⌊c*k⌋₊ δ p) (hδ : 0 ≤ δ) (hs' : n*δ ≤ 1/2)
    (hP : Admissible c P) (h : baseForm p P t) :
    ∃ C, Calibrated p P.1 P.2 C t (codeBound c n) := by
  have hr' := hr.mono (by linarith : c ≤ 2*c)
  choose B hb hi hu using first_correction hc hp hδ hs' hP h
  obtain ⟨F,hF,hf,hj,hv⟩ := last_correction hc hr hP (receive_size p hi)
  let C := fun a => direct p P a - B a + F a
  refine ⟨C,?_,?_,?_,fun a => (h.1 a).trans codeBound_ge,?_⟩
  · intro a
    change mask P a * (direct p P a - B a + F a) = _
    rw [Matrix.mul_add,Matrix.mul_sub,direct_range hP,hb,hf]
  · apply receive_exact
    unfold C
    rw [receive_add,receive_sub,hF,sub_add_cancel]
    exact direct_exact hr' hP
  · intro a
    refine (norm_add_le _ _).trans (((add_le_add ((norm_sub_le _ _).trans (add_le_add
      (direct_norm hr' hP a) ((op_le_hs _).trans (hi a)))) ((op_le_hs _).trans
      (hj a)))).trans ?_)
    exact le_trans (by linarith : (2:ℝ)+budget n+2*budget n ≤ 3+3*budget n) (le_max_left _ _)
  intro a d
  have he : orientationError p P.1 P.2 C t a d =
      orientationError p P.1 P.2 (direct p P) t a d - B a * (p d).valᴴ +
      F a * (p d).valᴴ := by
    simp only [orientationError,C,Matrix.add_mul,Matrix.sub_mul]
    abel
  rw [he]
  apply CubeBound.product
  exact ((hu a d).add (hv a d)).mono (by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

def align (p : Orient (Pair k) n) (a : Fin n) := p a * (p 0)⁻¹

@[simp] theorem align_zero (p : Orient (Pair k) n) : align p 0 = 1 := mul_inv_cancel _

theorem align_val (p : Orient (Pair k) n) (a : Fin n) :
    (align p a).val = (p a).val * (p 0).valᴴ := rfl

theorem align_corrected [NeZero k] {C : Fin n → CMatrix (Pair k)} {b : ℝ}
    {X Y : Fin n → CMatrix (Fin k)} (h : Calibrated p X Y C t b) :
    Calibrated (align p) X Y (fun a => C a * (p 0).valᴴ) t b := by
  have hu : (p 0).val * (p 0).valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (p 0).property
  have hv : (p 0).valᴴ * (p 0).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (p 0).property
  refine ⟨?_,?_,?_,h.scalar,?_⟩
  · intro a
    rw [← Matrix.mul_assoc,h.range]
  · have hi (a) : (align p a).valᴴ * (C a * (p 0).valᴴ) =
        (p 0).val * ((p a).valᴴ * C a) * (p 0).valᴴ := by
      simp only [align_val,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp_rw [hi]
    rw [← Finset.sum_mul,← Finset.mul_sum,h.exact_sum,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]
  · exact fun a => (op_contract_right (adjoint_contract (rotation_norm _)) _).trans (h.bounded a)
  · intro a d
    rw [orientationError,align_val,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc (C a),hv,Matrix.mul_one]
    exact h.product a d

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
