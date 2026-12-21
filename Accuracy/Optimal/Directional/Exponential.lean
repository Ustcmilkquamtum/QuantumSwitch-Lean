import Accuracy.Optimal.Directional.Budget

/-!
# A common exponential estimate for all sufficiently small tilts

Both the positive counting test and the inverse signed probe can be
pulled through each physical step. For the latter test the off-diagonal
part is zero after the future memory is included.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

variable [NeZero k] [NeZero K] {R : ℕ} {X Y E : Register}
    (S : Setting k K q R) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ) (hr : weight r = 1)
    (U : Basis k) (i : Fin (q+1)) {L : ℝ} (hL : 1 ≤ L) (hq : load q k ≤ L)
    (hcap : Capacity K k R S.c L) (u v : Axes k) {t : ℝ}

include hr hL hq hcap in
theorem exponential (hu : |t| ≤ slope S.B)
    (A : CMatrix (Release k)) (ha : A.PosSemidef)
    (h : A ≤ Double.test u v (gain t) ∨
      ∃ g d : Bit, g ≠ d ∧ A = u.represent (Signed.probe v g d t)⁻¹) :
    energy (power i.val A ⊗ₖ (1 : CMatrix ((procedure S a P F r).X i)))
      (prefixVector S a P F r U i) ≤ Real.exp (Double.rate K S.c S.B * L * t^2) := by
  have ht' := hu.trans (slope_le S.large)
  have hts : t^2 < 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have hg := (control_gain (abs_nonneg _) ht').1
  have hb := charge_small (k := k) S.large (abs_nonneg t) hu
  have hc := cost_bound hcap hL hq S.large (abs_nonneg t) hu
  simp only [gain,sq_abs] at hg hb hc
  have ha' : 0 ≤ chargeRate k S.B (gain t) := by unfold chargeRate; positivity
  have hz : 0 ≤ burn k S.B (gain t) := by unfold burn; positivity
  let D := account S a P F r hr U u v hg ha' hb
  refine (energy_mono (kron_mono (power_positive ha) (D.lower i)) _).trans
    ((D.telescope hz ha ?_ i).trans (Real.exp_le_exp.mpr ?_))
  · rcases h with h|⟨g,d,hgd,rfl⟩
    · intro s
      have hl := zero_le_one.trans (D.lower s.succ)
      exact (sandwich_mono (kron_mono_left hl.posSemidef h) _).trans (D.step s)
    exact D.tilted hgd hts
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hz)).trans hc

include hr hL hq hcap in
theorem signed_power (hu : |t| ≤ slope S.B) {g d : Bit} (hgd : g ≠ d) :
    energy ((u.rep i.val).act (Signed.probe v g d t)⁻¹ ⊗ₖ
      (1 : CMatrix ((procedure S a P F r).X i))) (prefixVector S a P F r U i) ≤
        Real.exp (Double.rate K S.c S.B * L * t^2) := by
  have hts : t^2 < 1 := by nlinarith [sq_abs t,abs_nonneg t,hu.trans (slope_le S.large)]
  exact exponential S a P F r hr U i hL hq hcap u v hu _
    (u.represent_pos (Signed.probe_positive v hgd hts).inv.posSemidef)
    (Or.inr ⟨g,d,hgd,rfl⟩)

end QuantumSwitch.Accuracy.Optimal.Directional
