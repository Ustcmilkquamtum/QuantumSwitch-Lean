import Accuracy.Lower.Physical
import Accuracy.Lower.Mixed
import Accuracy.Lower.Normalization
import Accuracy.Lower.ProbeNorm

/-!
# Removing the normalization of the tilted input channel

Every branch has the same prescribed number of occurrences of the
tilted label. Removing the scalar from each query exposes a polynomial
in the ket variable without changing the private index type.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open QIT Matrix QuantumSwitch.Circuit
open scoped ComplexConjugate

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {M N : ℕ}

private theorem kron_scalar (z : ℂ) (U : LocalMap) (R : Register) :
    MatrixMap.kron (z • U) (Channel.idChannel R).map =
      z • MatrixMap.kron U (Channel.idChannel R).map := by
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,a,b⟩ ⟨⟨i',j'⟩,a',b'⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single, LinearMap.smul_apply,
    MatrixMap.kron_apply_kronecker, Matrix.smul_apply]
  simp [Matrix.kronecker, mul_assoc]

theorem scaled_run (c : Tree X Y Ω) (A : S → Bool) (z : ℂ) (U V : LocalMap) :
    c.run (fun s => if A s then z • U else V) =
      z ^ (names A Ω).card • c.run (fun s => if A s then U else V) := by
  induction c with
  | finish D => simp [run, names]
  | @query Y Ω s hs R next ih =>
    rw [run, run, ih]
    cases h : A s
    · rw [names_skip A Ω h]
      simp [LinearMap.smul_comp]
    · have ho : s ∉ names A Ω := fun h => hs (names_sub _ _ h)
      rw [names_insert A Ω h, Finset.card_insert_of_notMem ho, pow_succ]
      simp only [ite_true, kron_scalar, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm z]
  | branch M next ih =>
    rw [run, run]
    simp only [ih, LinearMap.smul_comp, Finset.smul_sum]

theorem Plan.scaled {c : Tree X Y Ω} (t : Plan c) (A : S → Bool) (z : ℂ) :
    MatrixMap.ofKraus (t.base (probe A z)) =
      (density z : ℂ) ^ (names A Ω).card •
        c.run (fun s => if A s then (tilted z).map else (tilted 0).map) := by
  rw [← t.kraus, ← scaled_run]
  apply run_congr
  intro i _
  cases h : A i
  · simp only [probe, h, Bool.false_eq_true, ite_false]
    exact ground_map.symm
  · simp only [probe, h, ite_true]
    exact tilt_scale z

/-- The physically earlier label is chosen to be last on the ideal
control branch p. -/
def early (p : Bit) : Slots M N → Bool := if p = 0 then other isA else isA

@[simp] theorem early_zero : (early 0 : Slots M N → Bool) = other isA := rfl
@[simp] theorem early_one : (early 1 : Slots M N → Bool) = isA := rfl

variable {c : SwitchCircuit Qubit M N} {ε : ℝ}

theorem probe_error (h : c.Simulates ε) (p : Bit) (z : ℂ) (i j u v : CT) :
    ‖c.run (fun s => if early p s then (tilted z).map else (tilted 0).map)
      (Matrix.single i j 1) u v - (ideal p z).map (Matrix.single i j 1) u v‖ ≤ 8 * ε := by
  have hp : p = 0 ∨ p = 1 := by fin_cases p <;> decide
  rcases hp with rfl | rfl
  · have he : (fun s : Slots M N => if early 0 s then (tilted z).map else (tilted 0).map) =
        fun s => (Sum.elim (fun _ => tilted 0) (fun _ => tilted z) s).map := by
      funext s; cases s <;> rfl
    rw [he]
    exact simulated_entry h (tilted 0) (tilted z) i j u v
  · have he : (fun s : Slots M N => if early 1 s then (tilted z).map else (tilted 0).map) =
        fun s => (Sum.elim (fun _ => tilted z) (fun _ => tilted 0) s).map := by
      funext s; cases s <;> rfl
    rw [he]
    exact simulated_entry h (tilted z) (tilted 0) i j u v

def number (M N : ℕ) (p : Bit) : ℕ :=
  (names (early p : Slots M N → Bool) Finset.univ).card

@[simp] theorem number_zero : number M N 0 = N := by rw [number, early_zero, names_B]
@[simp] theorem number_one : number M N 1 = M := by rw [number, early_one, names_A]

def allowance (ε : ℝ) := 32 * Real.exp 3 * ε

theorem allowance_bound (hε : 0 ≤ ε) : 4 * (8 * ε) ≤ allowance ε := by
  unfold allowance
  nlinarith [mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)) hε]

theorem allowance_nonneg (hε : 0 ≤ ε) : 0 ≤ allowance ε := by
  unfold allowance; positivity

theorem density_growth {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = (Real.sqrt m)⁻¹) :
    density z ^ m ≤ Real.exp 3 := by
  refine le_trans (pow_le_pow_left₀ (density_pos z).le ?_ m) (gain_on_circle m hm hz)
  unfold density gain
  nlinarith [sq_nonneg ‖z‖]

namespace Plan

def amp (t : Plan c) (p i : Bit) (z : ℂ) (y : CT) :=
  line (t.base (probe (early p) z)) (p,i) y

def key (t : Plan c) (p i : Bit) := line (t.base ground) (p,i) (p,i)

@[simp] theorem amp_key (t : Plan c) (p i : Bit) : t.amp p i 0 (p,i) = t.key p i := by
  simp [amp, key]

theorem line_ground (t : Plan c) (h : c.Simulates ε) (p q i : Bit) (u v : CT) :
    ‖overlap (line (t.base ground) (p,i) u) (line (t.base ground) (q,i) v) -
      Matrix.single (q,i) (p,i) (1 : ℂ) v u‖ ≤ 8 * ε := by
  have hf : c.run (fun s => MatrixMap.ofKraus (ground s)) =
      (c.output (tilted 0) (tilted 0)).map := by
    change _ = c.run (fun s => (Sum.elim (fun _ => tilted 0) (fun _ => tilted 0) s).map)
    apply run_congr
    intro s _
    cases s <;> exact ground_map.symm
  have hb := simulated_entry h (tilted 0) (tilted 0) (q,i) (p,i) v u
  rw [ideal_ground, ← hf, t.kraus, ← cross_self, cross_single] at hb
  exact hb

theorem key_close (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε) (p q i : Bit) :
    weight (t.key p i - t.key q i) ≤ allowance ε := by
  have he (p q : Bit) : ‖overlap (t.key p i) (t.key q i) - 1‖ ≤ 8 * ε := by
    simpa [key] using t.line_ground h p q i (p,i) (q,i)
  have H := residual_weight (z := 1) (C := 1) (δ := 8 * ε)
    (x := t.key p i) (y := t.key q i) (by simp)
    (by simpa using he p p) (by simpa using he p q)
    (by simpa using he q p) (he q q)
  rw [one_smul] at H
  exact H.trans (allowance_bound hε)

theorem wrong (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p i : Bit) (y : CT) (hy : y ≠ (p,i)) :
    weight (line (t.base ground) (p,i) y) ≤ allowance ε := by
  have hb := t.line_ground h p p i y y
  rw [overlap_self, show Matrix.single (p,i) (p,i) (1 : ℂ) y y = 0 by
    simp [Ne.symm hy], sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)] at hb
  linarith [allowance_bound hε]

theorem amp_error (t : Plan c) (h : c.Simulates ε) (p i u v : Bit) (z : ℂ) :
    ‖overlap (t.amp p i z (p,u)) (t.amp p i z (p,v)) -
      conj (visible z i u) * visible z i v *
        ((density z : ℂ) ^ (number M N p) * (density z : ℂ)⁻¹)‖ ≤
      density z ^ (number M N p) * (8 * ε) := by
  have hb := probe_error h p z (p,i) (p,i) (p,v) (p,u)
  let a := (density z : ℂ) ^ (number M N p)
  have he := mul_le_mul_of_nonneg_left hb (norm_nonneg a)
  rw [ideal_pp, ← norm_mul, mul_sub] at he
  have hx (U : t.env → CMatrix CT) :
      overlap (line U (p,i) (p,u)) (line U (p,i) (p,v)) =
        cross U U (Matrix.single (p,i) (p,i) 1) (p,v) (p,u) :=
    (cross_single U U _ _ _ _).symm
  rw [amp, amp, hx, cross_self, scaled, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  have ha : ‖a‖ = density z ^ (number M N p) := by
    unfold a
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (density_pos z).le]
  rw [ha, show a * ((density z : ℂ)⁻¹ * (conj (visible z i u) * visible z i v)) =
      conj (visible z i u) * visible z i v * (a * (density z : ℂ)⁻¹) by ring] at he
  exact he

theorem amp_residual (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε) (p : Bit)
    (hm : 0 < number M N p) {z : ℂ} (hz : ‖z‖ = (Real.sqrt (number M N p))⁻¹) :
    weight (t.amp p 1 z (p,0) - z • t.amp p 1 z (p,1)) ≤ allowance ε := by
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have H := residual_weight (z := z)
    (C := (density z : ℂ) ^ (number M N p) * (density z : ℂ)⁻¹)
    (δ := density z ^ (number M N p) * (8 * ε))
    (x := t.amp p 1 z (p,0)) (y := t.amp p 1 z (p,1)) hz1
    (by simpa [visible] using t.amp_error h p 1 0 0 z)
    (by simpa [visible] using t.amp_error h p 1 0 1 z)
    (by simpa [visible] using t.amp_error h p 1 1 0 z)
    (by simpa [visible] using t.amp_error h p 1 1 1 z)
  have hg := mul_le_mul_of_nonneg_right (density_growth hm hz) hε
  exact H.trans (by unfold allowance; nlinarith)

end Plan
end QuantumSwitch.Accuracy.Lower
