import Accuracy.Blocks.Tests
import Accuracy.Blocks.Population

/-!
# Bounds on the no-jump transition

The use of a Bell input accounts for the leading factor two in the
squared transition norm. The selected mass w applies to the Bell
input. No equality of the two separate basis-input masses is assumed.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {J : Type} [Fintype J] {W : J → Register} {m : J → ℕ}
  {ε w : ℝ} {z : ℂ} {X : View Q Q W m}

theorem row_smul {A : Type} [Fintype A] (z : ℂ) (M : Matrix Unit A ℂ) :
    mass (z • M) = ‖z‖^2 * mass M := by
  simp only [mass_abs,Matrix.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem transfer_mass {A : Type} [Fintype A] {M N : Matrix Unit A ℂ} (hε : 0 ≤ ε)
    (hm : mass M ≤ 1) (hn : mass N ≤ 1) (he : mass (M-N) ≤ 2*ε) :
    |mass M - mass N| ≤ 4 * Real.sqrt ε := by
  have h₀ : Real.sqrt (mass M) ≤ 1 := by simpa using Real.sqrt_le_sqrt hm
  have h₁ : Real.sqrt (mass N) ≤ 1 := by simpa using Real.sqrt_le_sqrt hn
  have hd : Real.sqrt (mass (M-N)) ≤ 2 * Real.sqrt ε := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hε]; linarith⟩
  have hw := abs_real_trace_le (M*Mᴴ-N*Nᴴ)
  rw [Matrix.trace_sub,Complex.sub_re] at hw
  exact (hw.trans (purified_sub M N)).trans ((mul_le_mul (add_le_add h₀ h₁)
    hd (Real.sqrt_nonneg _) (by norm_num)).trans (le_of_eq (by ring)))

def transition (X : View Q Q W m) := 2 * mass (entry (1,0) * rows X)

theorem radial_error (hz : ‖z‖ ≤ 1) (hε : 0 ≤ ε) (he : ε ≤ 1) (h : Tested X z ε)
    (hw : mass (rows X) ≤ 1) (hd : |pop X 0 - pop X 1| ≤ 20 * Real.sqrt ε) :
    |transition X - loss z * mass (rows X)| ≤ 50 * Real.sqrt ε := by
  obtain ⟨hu,hb⟩ := h.quiet hz
  have hs : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  have ha := mass_nonneg (entry (0,0) * rows X)
  have hu' := mass_nonneg (entry (0,1) * rows X)
  have hv := mass_nonneg (entry (1,0) * rows X)
  have hb' := mass_nonneg (entry (1,1) * rows X)
  rw [← pop_sum] at hw
  rw [← pop_sum,transition,loss]
  have hr : |(1+‖z‖^2) * (pop X 0 - pop X 1)| ≤ 40 * Real.sqrt ε := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+‖z‖^2)]
    exact (mul_le_mul (show 1 + ‖z‖^2 ≤ 2 by linarith) hd (abs_nonneg _) (by norm_num)).trans
      (le_of_eq (by ring))
  unfold pop at hw hr ⊢
  have hm := transfer_mass (M := entry (1,1) * rows X) (N := z • (entry (0,0) * rows X))
    hε (by linarith) (by rw [row_smul]; exact (mul_le_of_le_one_left ha hs).trans (by linarith))
    (hb.trans (mul_le_mul_of_nonneg_right (by linarith) hε))
  rw [row_smul] at hm
  have hx := (mul_le_of_le_one_left hu' hs).trans
    (hu.trans (Real.le_sqrt_of_sq_le (show ε^2 ≤ ε by nlinarith)))
  have hy := mul_nonneg (sq_nonneg ‖z‖) hu'
  rw [abs_le] at hr hm ⊢
  constructor <;> linarith

theorem radial {q : ℕ} (hz : ‖z‖ ≤ 1) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (h : Tested X z ε) (hw : ∑ j, (hidden (X j)).trace.re = w) (hw' : w ≤ 1)
    (hc : ∑ j, (m j : ℝ) * (hidden (X j)).trace.re ≤ q * loss z)
    (hd : ∑ j, traceNorm (decouple (hidden (X j))) ≤ 20 * Real.sqrt ε) :
    loss z * (w - q * loss z) - 50 * Real.sqrt ε ≤ transition X ∧
    transition X ≤ loss z * w + 50 * Real.sqrt ε := by
  obtain ⟨ha,hb⟩ := rows_probability X hw hc
  have hr := abs_le.mp (radial_error hz hε he h (hb.trans hw') ((pop_bound _).trans hd))
  have hs := loss_nonneg hz
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hb hs]

end QuantumSwitch.Accuracy.Blocks
