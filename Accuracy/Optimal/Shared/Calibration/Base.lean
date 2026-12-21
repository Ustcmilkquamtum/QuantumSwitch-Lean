import Accuracy.Optimal.Shared.Calibration.Chain

/-! # An exact average with a bounded Hilbert--Schmidt exception -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} [NeZero k] [NeZero n] {c : ℝ} {P Q : Cuts k n}
  {p : Orient (Pair k) n} {Ω : Set (Orient (Pair k) n)}

omit [NeZero n] in
theorem inv_sqrt : (k:ℝ)⁻¹ ≤ (Real.sqrt k)⁻¹ := by
  have hk := NeZero.pos k
  rw [← one_div (k:ℝ),← one_div (Real.sqrt k)]
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr
    ⟨by positivity,le_self_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ k)) (by decide)⟩)

omit [NeZero n] in
theorem step_sqrt : step k ≤ (Real.sqrt k)⁻¹ := by
  have hk := NeZero.pos k
  refine (step_end _).trans (le_trans ?_ inv_sqrt)
  rw [← one_div (k:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem terminal_shift (h : Robust c p) (hP : Admissible c P) (hQ : Admissible c Q)
    (hq : ‖P-Q‖ ≤ step k) (t : Fin n → ℂ) (ht : ∀ a, ‖t a‖ ≤ 3)
    (he : ∀ a d, responseMean Q a d = if a = d then t a • mask Q a else 0)
    (a d : Fin n) :
    ‖orientationError p P.1 P.2 (direct p P) t a d -
      centerAt (response Q a d) p‖ ≤ 8330 / Real.sqrt k := by
  have hi := (increment_control (Ω:={p}) (fun q hq => by
    obtain rfl : q = p := hq
    exact h) hP hQ a d).op p (Set.mem_singleton p)
  have hi' : ‖response P a d p - response Q a d p‖ ≤ 8320 * (Real.sqrt k)⁻¹ :=
    hi.trans (mul_le_mul_of_nonneg_left (hq.trans step_sqrt) (by norm_num))
  have hm : ‖(if a = d then t a • mask P a else 0) - responseMean Q a d‖ ≤
      6 * (Real.sqrt k)⁻¹ := by
    rw [he]
    by_cases had : a = d
    · rw [ite_eq_left had,ite_eq_left had,← smul_sub,norm_smul]
      exact (mul_le_mul (ht a) ((mask_gap hP hQ a).trans
        (mul_le_mul_of_nonneg_left (hq.trans step_sqrt) (by norm_num))) (norm_nonneg _)
        (by norm_num)).trans_eq (by ring)
    simp [had]
  change ‖direct p P a * (p d).valᴴ - (if a = d then t a • mask P a else 0) -
    (response Q a d p - responseMean Q a d)‖ ≤ _
  rw [sub_sub_sub_comm,div_eq_mul_inv]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (response P a d p) _).trans (add_le_add
      ((direct_response h hP a d).trans (mul_le_mul_of_nonneg_left inv_sqrt
        (by norm_num))) hi')) hm).trans_eq ?_)
  ring

def basicCost (n : ℕ) := 8330 + 4*unitCost n

def baseForm (p : Orient (Pair k) n) (P : Cuts k n) (t : Fin n → ℂ) :=
  (∀ a, ‖t a‖ ≤ 3) ∧ ∀ a d, Parts (orientationError p P.1 P.2 (direct p P) t a d)
    (basicCost n / Real.sqrt k) (4 * unitDebt n)

theorem base_choice (hΩ : MeasurableSet Ω)
    (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k))
    (h : ∀ p ∈ Ω, Robust c p) :
    ∃ p ∈ Ω, ∀ P, Admissible c P → ∃ t, baseForm p P t := by
  choose s hs using grid c k n
  obtain ⟨p,hp,hl⟩ := uniform_choice hΩ hw h hs
  refine ⟨p,hp,?_⟩
  intro P hP
  choose R hr hq using fun i => (hs i).cover P hP
  have hμ : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-(k:ℝ)) :=
    hw.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  have hR := (hs k).valid _ (hr k)
  obtain ⟨t,ht,he⟩ := scalar_mean hΩ h hμ hR
  refine ⟨t,ht,?_⟩
  intro a d
  have hu := Parts.op (terminal_shift (h p hp) hP hR (hq k) t ht he a d)
  have hg := hu.add (telescoped hs hl R hr hq a d)
  rw [sub_add_cancel,zero_add] at hg
  exact hg.mono (le_of_eq (by unfold basicCost; ring)) le_rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
