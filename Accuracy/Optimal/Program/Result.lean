import Accuracy.Optimal.Moments.Settings
import Accuracy.Optimal.Program.Averaged
import Accuracy.Optimal.Program.Joint

/-! # Simultaneous program bound for adaptive prefixes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R n : ℕ} [NeZero k] {ρ : ℝ} {F : CMatrix (Data k)}
variable {J : Type} [Fintype J]
  (D : J → Bank k 0) (f : (z : J) → CMatrix (Data k) → (D z).bundle R → ℂ)

theorem thresholds {q : ℕ} {C : ℝ} (hc : 1 ≤ C) (hL : 1 ≤ load q k)
    (hn : n ≤ q) (he : R = ⌈C*k*load q k⌉₊) :
    k ≤ R ∧ n ≤ k*R := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have h : k*load q k ≤ (R : ℝ) := by
    rw [he,mul_assoc]
    exact (le_mul_of_one_le_left (mul_nonneg hk (zero_le_one.trans hL)) hc).trans (Nat.le_ceil _)
  refine ⟨Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right hk hL).trans h),hn.trans ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,← load_id (k := k) q,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hk


/-- Draft 3, Lemma S5.8. One measurement works for every threshold and
both groups. The coefficient of R is 28 / rate ρ, depending only on the
fixed helper probability ρ. The hypothesis n ≤ k R follows from the
choice of retirement threshold for a prefix of at most q slots. -/
theorem program_bound (hp : 0 < ρ) (hl : ρ ≤ 1) (hr : k ≤ R)
    (hm : n ≤ k*R) (h : Generated D f ρ n) :
    ∃ p : J → Sample k → ℝ,
      Joint (X := fun z => (D z).bundle R) f p ∧
      (∀ z, (∀ x, 0 ≤ p z x) ∧
        Integrable (p z) (standard (Data k × Data k)) ∧
        (∫ x, p z x ∂standard (Data k × Data k)) =
          ∫ U : Basis k, weight (f z U.val) ∂unitaryHaarMeasure) ∧
      ∀ u : ℝ, 1 ≤ u → Good R (rate ρ) u (retired D) p := by
  obtain ⟨p,hp'⟩ := joint_observe (X := fun z => (D z).bundle R) (f := f) h.1
  have hobs := hp'.observation
  refine ⟨p,hp',fun z => ⟨(hobs z).pos,(hobs z).normalization⟩,?_⟩
  intro u hu
  obtain ⟨ht,hb,_⟩ := match_rate hp hl
  obtain ⟨E,hm',hs,hh⟩ := simultaneous (X := fun z => (D z).bundle R)
    (f := f) hobs (used_positive D n R) (used_trace D hr hm) hr ht hb
      (by norm_num) le_rfl (averaged_tilt D f hr hp hl h) hu
  exact ⟨E,hm',hs,fun z x hx => used_upper D ht z (hh z x hx)⟩

end QuantumSwitch.Accuracy.Optimal.Program
