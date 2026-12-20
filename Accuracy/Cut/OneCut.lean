import Accuracy.Cut.OneBell
import Accuracy.Cut.Selection

/-!
# One query to the second channel, including adaptive query time

The first estimate uses the outcome channel and two constant flags.
The private estimate follows from the corrected-unitary argument, valid
before the first query to the second channel, even when later first-label
calls occur. The number of earlier calls is bounded by the actual
inventory instead of padding short histories.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T J : Register} {S : Type} [DecidableEq S] {Ω : Finset S}
  {a : S → Bool} {c : Machine S T Ω} {D : Events T J}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (V : ReferenceIsometry I T) {e u v : T} {K L : CMatrix I} {p ε : ℝ}

theorem Routes.front_close (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (hu : Outside V u) (hv : Outside V v) (huv : u ≠ v)
    (ht : Test p K L) (e : T) :
    Close (view (front V e D 0 K L) - ideal V e K L) (4*ε) := by
  have hc : Kᴴ * K + Lᴴ * L = 1 := by rw [ht.complete,sub_add_cancel]
  intro E hE
  have hw := d.one_effect V hn h _ _ (channel_run V e K L hc) huv
    (flag_fixed hu e K L hc) (flag_fixed hv e K L hc) 0 hE
  rw [desired,ite_eq_left rfl,reference_ideal] at hw
  exact hw

theorem Routes.front_tests (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (he : Outside V e) (hu : Outside V u) (hv : Outside V v)
    (huv : u ≠ v) (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8)
    (ht : Test p K L) :
    Measurements V 1 28 ε p (num a Ω) K L (front V e D 0 K L) := by
  have hc : Kᴴ * K + Lᴴ * L = 1 := by rw [ht.complete,sub_add_cancel]
  have ha := channel_run V e K L hc
  have hh := d.front_close V hn h hu hv huv ht e
  have hk : 0 < (code K).trace.re := by linarith [(code_trace ht).2,code_trace_sum ht]
  constructor
  · exact d.normalized V _ _ ha 0
  · have hm := d.count _ _ ha (2*p) (by positivity)
      (trial_rare V e K L (by positivity) ht.upper) (prepare V 0)
    refine hm.trans ?_
    rw [← mass,prepare_mass]
    exact le_of_eq (by ring)
  · exact (d.decoupled h (by decide : (0 : Fin 2) ≠ 1) hε h₁ V _ _ ha).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  · have hw := (abs_le.mp (hh.weight
      (good_projection (Code.perp_adjoint V) (Code.perp_idem V)))).2
    change ((off V * (view (front V e D 0 K L) - ideal V e K L)).trace.re) ≤ _ at hw
    rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,off_ideal V e K L he] at hw
    linarith
  · have hw := (abs_le.mp (hh.gap_test V ht hp' hε)).2
    rw [Matrix.mul_sub,gap_ideal V e K L he hk,sub_zero] at hw
    exact hw

theorem one_cut (hn : num (other a) Ω = 1) (h : Simulates a c 0 ε)
    (hk : 2 ≤ Fintype.card I) (he : Outside V e) (hu : Outside V u)
    (hv : Outside V v) (huv : u ≠ v) (hε : 0 < ε) (h₁ : ε ≤ threshold 28) :
    rate 28 * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (num a Ω : ℝ) := by
  obtain ⟨J,D,d⟩ := exists_routes a c (by rw [hn]; norm_num)
  exact lower V (front V e D 0) hk (by norm_num) le_rfl hε h₁
    (fun j => (Nat.le_add_left _ _).trans (d.length j)) (front_poly V e D 0)
    (fun _ hp hp' _ _ ht => d.front_tests V hn h he hu hv huv hε.le
      (h₁.trans (threshold_le_one _)) hp hp' ht)

end QuantumSwitch.Accuracy.Cut
