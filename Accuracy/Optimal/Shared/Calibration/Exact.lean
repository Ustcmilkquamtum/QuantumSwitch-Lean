import Accuracy.Optimal.Shared.Calibration.Trim

/-! # A finite restoration terminating in an exact inverse -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {t c : ℝ} {B : CMatrix (Pair k)} {p : Orient (Pair k) n}
  {P R : Cuts k n} {F G : Fin n → CMatrix (Pair k)}

theorem receive_add (p : Orient (Pair k) n) (F G : Fin n → CMatrix (Pair k)) :
    receive p (fun i => F i + G i) = receive p F + receive p G := by
  simp only [receive,avg,Matrix.mul_add,Finset.sum_add_distrib,smul_add]

theorem receive_sub (p : Orient (Pair k) n) (F G : Fin n → CMatrix (Pair k)) :
    receive p (fun i => F i - G i) = receive p F - receive p G := by
  simp only [receive,Matrix.mul_sub,avg_sub]

theorem receive_direct (h : Robust c p) (hP : Admissible c P) (B : CMatrix (Pair k)) :
    receive p (fun i => direct p P i * B) = B := by
  simp only [receive,← Matrix.mul_assoc]
  rw [← avg_mul,direct_exact h hP,Matrix.one_mul]

theorem receive_size [NeZero k] [NeZero n] (p : Orient (Pair k) n)
    (hf : ∀ i, hs (F i) ≤ t) : hs (receive p F) ≤ t :=
  avg_hs _ fun i => (hs_mul_left _ _).trans
    ((mul_le_of_le_one_left (hs_nonneg _) (adjoint_contract (rotation_norm _))).trans (hf i))

variable [NeZero k]

theorem restore_rounds (hc : 0 < c) (h : Robust (2*c) p) (hP : Admissible c P)
    (j : ℕ) (ht : 0 < t) (hb : hs B ≤ t) :
    ∃ F, receive p F = B ∧ (∀ a, mask P a * F a = F a) ∧
      (∀ a, hs (F a) ≤ 2*t) ∧
      ∀ a d, CubeBound (F a * (p d).valᴴ) ((2*t / Real.sqrt c)/Real.sqrt k + 2*t*step j) := by
  induction j generalizing B t with
  | zero =>
    have h' := h.mono (show c ≤ 2*c by linarith)
    have he (a) : hs (direct p P a * B) ≤ 2*t :=
      (hs_mul_left _ _).trans (mul_le_mul (direct_norm h' hP a) hb (hs_nonneg _) (by norm_num))
    refine ⟨_,receive_direct h' hP B,fun a => ?_,he,fun a d => ?_⟩
    · rw [← Matrix.mul_assoc,direct_range hP]
    rw [step_zero,mul_one]
    exact CubeBound.op (((op_contract_right (adjoint_contract (rotation_norm _)) _).trans
      ((op_le_hs _).trans (he a))).trans (le_add_of_nonneg_left (by positivity)))
  | succ j ih =>
    obtain ⟨R,hR,hr,hu⟩ := trimmed hP hc ht hb p
    let D := trimMap p R B
    have hz : hs (B - receive p D) ≤ t/2 := by
      rw [show D = trimMap p R B from rfl,receive_trim]
      exact (hs_mul_left _ _).trans ((mul_le_mul (h R hR) hb (hs_nonneg _)
        (by norm_num)).trans (by linarith))
    obtain ⟨F,hF,hf,hi,hj⟩ := ih (half_pos ht) hz
    refine ⟨fun a => D a + F a,?_,?_,?_,?_⟩
    · rw [receive_add,hF,add_sub_cancel]
    · intro a
      unfold D trimMap
      rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,hf]
    · intro a
      exact (hs_triangle _ _).trans ((add_le_add ((trim_size hR p a).trans hb)
        (hi a)).trans_eq (by ring))
    intro a d
    rw [Matrix.add_mul]
    exact (((hu a).adjoint_right (p d)).add (hj a d)).mono (le_of_eq
      (by rw [step_succ]; ring))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
