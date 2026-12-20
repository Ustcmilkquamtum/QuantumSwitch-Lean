import Accuracy.Lower.Frame.ProtocolBound

/-!
# From the response estimate to the cubic lower bound

Squaring a single nonnegative difference eliminates the square root.
The padding to k² rounds is absorbed using the fixed-error lower bound.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open MeasureTheory

variable {k n d M N : ℕ} {ε b K c : ℝ}

def HasLaw (k : ℕ) (K b : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), SFinite μ ∧
    ∃ l : Law k μ K, b ≤ baseline k l.I

def Samples : Prop :=
  ∃ (K b : ℝ) (k₀ : ℕ), 0 ≤ K ∧ 0 < b ∧ ∀ k ≥ k₀, HasLaw k K b

def threshold (K b : ℝ) : ℝ := b^2 / (3072^2 + 32*K*b)

theorem threshold_pos (hK : 0 ≤ K) (hb : 0 < b) : 0 < threshold K b := by
  unfold threshold
  positivity

theorem response_cubic [NeZero k] (hK : 0 ≤ K) (hb : 0 < b) (hε : 0 ≤ ε)
    (hkn : k^2 ≤ n)
    (h : b ≤ 3072 * errorScale n k ε + 16 * K * k^2 * ε) :
    threshold K b * k^4 ≤ (n : ℝ)^3 * ε := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (NeZero.pos k)
  have hp : (k : ℝ)^2 ≤ n := by exact_mod_cast hkn
  let x := (n : ℝ)^3 * ε * ((k : ℝ)⁻¹)^4
  let y := 3072 * errorScale n k ε
  have hm : (k : ℝ)^2 * ε ≤ x := by
    calc
      _ = ((k : ℝ)^2)^3 * ε * ((k : ℝ)⁻¹)^4 := by field_simp
      _ ≤ _ := by unfold x; gcongr
  have hy : y^2 = 3072^2 * x := by
    unfold y x errorScale
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hx : b ≤ y + 16*K*x := by
    refine h.trans ?_
    rw [mul_assoc (16*K)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))
  have hf : threshold K b ≤ x := by
    apply (div_le_iff₀ (by positivity : 0 < (3072:ℝ)^2 + 32*K*b)).mpr
    nlinarith only [sq_nonneg (y-b), mul_le_mul_of_nonneg_left hx hb.le, hy]
  calc
    _ ≤ x * (k : ℝ)^4 := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by unfold x; field_simp

theorem HasLaw.lower [NeZero k] (hl : HasLaw k K b) (hk : 6*k ≤ d)
    (hK : 0 ≤ K) (hb : 0 < b) (hε : 0 ≤ ε)
    {C : SwitchCircuit (.dim d) M N} (h : C.Simulates ε) :
    threshold K b * k^4 ≤ ((2 * max (M+N) (k^2) : ℕ) : ℝ)^3 * ε := by
  obtain ⟨Ω,m,μ,hμ,l,hb'⟩ := hl
  exact response_cubic hK hb hε (by omega) (hb'.trans (protocol_lower h hk hε hK l))

def largeConstant (c K b : ℝ) : ℝ :=
  threshold K b / (12^4 * (2 * (1 + c⁻¹))^3)

theorem largeConstant_pos (hc : 0 < c) (hK : 0 ≤ K) (hb : 0 < b) :
    0 < largeConstant c K b := by
  have hp := threshold_pos hK hb
  unfold largeConstant
  positivity

theorem padded_cubic {q : ℕ} (hc : 0 < c) (hK : 0 ≤ K) (hb : 0 < b)
    (hε : 0 ≤ ε) (hk : k ≤ d) (hd : d ≤ 12*k) (hq : c * d^2 ≤ q)
    (hm : threshold K b * k^4 ≤ ((2 * max q (k^2) : ℕ) : ℝ)^3 * ε) :
    largeConstant c K b * d^4 ≤ (q : ℝ)^3 * ε := by
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hdk : (d : ℝ) ≤ 12*k := by exact_mod_cast hd
  have hk' : (k : ℝ)^2 ≤ c⁻¹ * q :=
    (le_inv_mul_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hkd 2) hc.le).trans hq)
  have hmax : ((2 * max q (k^2) : ℕ) : ℝ) ≤ 2 * (1 + c⁻¹) * q := by
    push_cast
    rw [mul_assoc, add_mul, one_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (le_add_of_nonneg_right (by positivity))
      (hk'.trans (le_add_of_nonneg_left (by positivity)))
  have hp := largeConstant_pos hc hK hb
  calc
    _ ≤ largeConstant c K b * (12*k : ℝ)^4 := by gcongr
    _ = (threshold K b * k^4) / (2 * (1 + c⁻¹))^3 := by
      unfold largeConstant
      rw [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (((2 * max q (k^2) : ℕ) : ℝ)^3 * ε) / (2 * (1 + c⁻¹))^3 :=
      div_le_div_of_nonneg_right hm (by positivity)
    _ ≤ ((2 * (1 + c⁻¹) * q)^3 * ε) / (2 * (1 + c⁻¹))^3 := by gcongr
    _ = _ := by
      have ht : 0 < 2 * (1 + c⁻¹) := by positivity
      rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 ht.ne')]

end QuantumSwitch.Accuracy.Lower.Frame
