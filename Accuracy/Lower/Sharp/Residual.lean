import Accuracy.Lower.Sharp.Moving
import Accuracy.Lower.Sharp.Stopping

/-!
# A vector form of (qubit-cauchy)

All visible coordinates and all private histories enter the squared
norms. The four visible coordinates are the only finite factor in
passing from coordinate bounds to the full vector.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

variable {M N : ℕ} {ε : ℝ} {c : SwitchCircuit Qubit M N}

theorem norm_identity (t : Plan c) (p i : Bit) (z : ℂ) :
    ∑ y : CT, weight (t.amp p i z y) = density z ^ number M N p := by
  have he := trace_baseline t (early p) z (Matrix.single (p,i) (p,i) 1)
  rw [Matrix.trace_single_eq_same, mul_one, Matrix.trace] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow]
  simp only [Matrix.diag_apply, cross_single] at he
  simp only [← overlap_self]
  exact he

theorem density_estimate {z : ℂ} {m : ℕ} (hz : ‖z‖ ≤ (Real.sqrt m)⁻¹) :
    density z ^ m ≤ Real.exp 1 :=
  (pow_le_pow_left₀ (density_pos z).le (density_disk hz) m).trans Real.one_add_inv_pow_le_exp

theorem norm_bound (t : Plan c) (p i : Bit) {z : ℂ}
    (hz : ‖z‖ ≤ (Real.sqrt (number M N p))⁻¹) :
    ∑ y : CT, weight (t.amp p i z y) ≤ Real.exp 1 :=
  (norm_identity t p i z).trans_le (density_estimate hz)

private theorem ideal_off {p q : Bit} (h : q ≠ p) (i j : Bit) (z : ℂ) :
    (ideal p z).map (Matrix.single (p,i) (p,i) 1) (q,j) (q,j) = 0 := by
  have hh : controlBlock (Matrix.single (p,i) (p,i) (1:ℂ)) q q = 0 := by
    ext x y
    simp [controlBlock, Ne.symm h]
  change controlBlock ((ideal p z).map (Matrix.single (p,i) (p,i) 1)) q q j j = 0
  unfold ideal
  obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> decide
  · split <;> rw [qSwitch_block_zero, hh, map_zero, map_zero, Matrix.zero_apply]
  · split <;> rw [qSwitch_block_one, hh, map_zero, map_zero, Matrix.zero_apply]

theorem off_bound (t : Plan c) (h : c.Simulates ε) {p q : Bit} (hq : q ≠ p)
    (i j : Bit) (z : ℂ) :
    weight (t.amp p i z (q,j)) ≤ density z ^ number M N p * (8*ε) := by
  have hb := probe_error h p z (p,i) (p,i) (q,j) (q,j)
  rw [ideal_off hq, sub_zero] at hb
  let a := (density z:ℂ) ^ number M N p
  have he := mul_le_mul_of_nonneg_left hb (norm_nonneg a)
  have ha : ‖a‖ = density z ^ number M N p := by
    rw [show a = _ from rfl, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_pos z).le]
  rw [← norm_mul, ha] at he
  have hself : cross (t.base (probe (early p) z)) (t.base (probe (early p) z))
      (Matrix.single (p,i) (p,i) 1) (q,j) (q,j) = (weight (t.amp p i z (q,j)):ℂ) := by
    rw [cross_single, ← overlap_self]
    rfl
  rw [cross_self, t.scaled, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul] at hself
  change ‖a * _‖ ≤ _ at he
  have hn := congrArg (fun x : ℂ => ‖x‖) hself
  dsimp only at hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)] at hn
  exact hn.symm.trans_le he

def residual (t : Plan c) (p i : Bit) (z : ℂ) (y : CT) :=
  if y = (p,i) then 0 else
    if y.1 = p then t.amp p i z y - z • t.amp p i z (p,i)
    else t.amp p i z y

def remainder (t : Plan c) (p i : Bit) (y : CT) :=
  if y = (p,i) then 0 else
    if y.1 = p then velocity t p i y - t.key p i
    else velocity t p i y

theorem residual_component (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p i : Bit) (hm : 0 < number M N p)
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt (number M N p))⁻¹) (y : CT) :
    weight (residual t p i z y) ≤ 32 * Real.exp 1 * ε := by
  have hg := mul_le_mul_of_nonneg_right (density_estimate hz) hε
  have hz' : ‖z‖ ≤ 1 :=
    hz.trans (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hm)))
  obtain ⟨q,j⟩ := y
  by_cases hq : q = p
  · subst q
    by_cases hj : j = i
    · subst j
      simp only [residual, ite_true, weight_zero]
      positivity
    have H := residual_weight (z := z)
      (C := (density z : ℂ) ^ number M N p * (density z : ℂ)⁻¹)
      (δ := density z ^ number M N p * (8 * ε))
      (x := t.amp p i z (p,j)) (y := t.amp p i z (p,i)) hz'
      (by simpa [visible, hj] using t.amp_error h p i j j z)
      (by simpa [visible, hj] using t.amp_error h p i j i z)
      (by simpa [visible, hj] using t.amp_error h p i i j z)
      (by simpa [visible] using t.amp_error h p i i i z)
    simp only [residual, Prod.mk.injEq, true_and, hj, ite_false, ite_true]
    exact H.trans (by linarith)
  · simp only [residual, Prod.mk.injEq, hq, false_and, ite_false]
    exact (off_bound t h hq i j z).trans (by linarith [mul_nonneg (Real.exp_pos 1).le hε])

theorem square_sum {J : Type} [Fintype J] (f : CT → J → ℂ) {u : ℝ}
    (h : ∀ y, weight (f y) ≤ u) : ∑ y, weight (f y) ≤ 4*u := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun y _ => h y).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card CT = 4 by decide,
    nsmul_eq_mul, Nat.cast_ofNat]

theorem residual_full (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p i : Bit) (hm : 0 < number M N p)
    {z : ℂ} (hz : ‖z‖ ≤ (Real.sqrt (number M N p))⁻¹) :
    ∑ y : CT, weight (residual t p i z y) ≤ 128 * Real.exp 1 * ε :=
  (square_sum _ (residual_component t h hε p i hm hz)).trans_eq (by ring)

theorem first_component (t : Plan c) (p i : Bit) (y : CT) :
    Entire (fun z => residual t p i z y) ∧
      tangent (fun z => residual t p i z y) = remainder t p i y := by
  have hf := amplitude_entire t p i y
  have hg := amplitude_entire t p i (p,i)
  by_cases h : y = (p,i)
  · simp only [residual, remainder, h, ite_true]
    exact ⟨fun _ => differentiable_const _, by funext j; simp [tangent]⟩
  by_cases hp : y.1 = p
  · simp only [residual, remainder, h, hp, ite_false, ite_true]
    exact ⟨hf.residual hg, by rw [hf.tangent_residual hg, Plan.amp_key]; rfl⟩
  simp only [residual, remainder, h, hp, ite_false]
  exact ⟨hf,rfl⟩

theorem decomposition (t : Plan c) (p i : Bit) (y : CT) :
    velocity t p i y = (if y = (p,1-i) then t.key p i else 0) +
      (if y = (p,i) then velocity t p i (p,i) else 0) + remainder t p i y := by
  obtain ⟨q,j⟩ := y
  by_cases hq : q = p
  · subst q
    fin_cases i <;> fin_cases j <;> norm_num [remainder]
  · simp [remainder, hq]

theorem remainder_full (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p i : Bit) (hm : 0 < number M N p) :
    ∑ y : CT, weight (remainder t p i y) ≤
      128 * Real.exp 1 * (number M N p:ℝ) * ε := by
  refine (square_sum (remainder t p i) (u := (number M N p:ℝ) * (32 * Real.exp 1 * ε)) ?_).trans_eq
    (by ring)
  intro y
  obtain ⟨hf,he⟩ := first_component t p i y
  rw [← he]
  exact hf.cauchy hm (by positivity) (fun _ hz => residual_component t h hε p i hm hz.le y)

theorem marked_full (t : Plan c) (p : Bit) (hm : 0 < number M N p) :
    ∑ y : CT, weight (T t p *ᵥ velocity t p 1 y) ≤
      4 * (number M N p:ℝ) * power M N :=
  (square_sum _ (velocity_power t p hm)).trans_eq (by ring)

end QuantumSwitch.Accuracy.Lower.FirstOrder
