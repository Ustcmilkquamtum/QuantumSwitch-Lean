import Accuracy.Lower.Sharp.Velocity
import Accuracy.Lower.Sharp.Wirtinger


/-!
# The ordered contraction with both branches tilted

The last marked call annihilates the trace. A later tilted call on
both branches multiplies the trace by a scalar, preserving this zero.
Real and imaginary derivatives of the overlap show explicitly that
the moving bra makes no contribution to the Wirtinger derivative.
-/

open Matrix QIT Complex
open QuantumSwitch.Accuracy.Lower.Sharp (wir)
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder
open Plan

variable {S : Type} [DecidableEq S] {X Y : Register} {Ω : Finset S} {c : Tree X Y Ω}

theorem trace_baseline (t : Plan c) (A : S → Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.base (probe A z)) (t.base (probe A z)) ρ).trace =
      (density z:ℂ) ^ (names A Ω).card * ρ.trace := by
  rw [cross_self, t.scaled, LinearMap.smul_apply, Matrix.trace_smul, smul_eq_mul]
  congr 1
  apply c.run_tp
  intro i
  split <;> exact Channel.tracePreserving _

theorem trace_once (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.once (other A) e (probe A z)) (t.base (probe A z)) ρ).trace = 0 := by
  induction t with
  | finish D U hu => simp [once, base]
  | query s hs R child ih =>
    rw [once, base]
    split
    · rename_i h
      have hA : A s = false := by simpa [other] using h
      have hp : probe A z s = plain := by simp [probe, hA]
      rw [cross_add_left, cross_join, cross_join, LinearMap.add_apply,
        Matrix.trace_add, LinearMap.comp_apply, LinearMap.comp_apply, ih,
        zero_add, trace_baseline, hp,trace_mark_plain,mul_zero]
    · rw [cross_join, LinearMap.comp_apply, ih]
  | branch M U hu child ih =>
    rw [once, base, cross_flat, LinearMap.sum_apply, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact trace_transport (U i) (ih i) ρ

theorem trace_twice (t : Plan c) (A : S → Bool) (e : Bool) (z : ℂ) (ρ : CMatrix X) :
    (cross (t.twice A e (probe A z)) (t.base (probe A z)) ρ).trace = 0 := by
  induction t with
  | finish D U hu => simp [twice, base]
  | query s hs R child ih =>
    rw [twice, base]
    split
    · rw [cross_add_left, cross_join, cross_join, LinearMap.add_apply,
        Matrix.trace_add, LinearMap.comp_apply, LinearMap.comp_apply, ih, zero_add]
      exact trace_once child A e z _
    · rw [cross_join, LinearMap.comp_apply, ih]
  | branch M U hu child ih =>
    rw [twice, base, cross_flat, LinearMap.sum_apply, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact trace_transport (U i) (ih i) ρ

variable {J : Type} [Fintype J] {f g : ℂ → J → ℂ}

private theorem directional {f : ℂ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0) (d : ℂ) :
    HasDerivAt (fun t : ℝ => f (t * d)) (a*d) 0 := by
  have h : HasDerivAt f a (((0:ℝ):ℂ)*d) := by simpa using hf
  have hh := h.comp ((0:ℝ):ℂ) ((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const d)
  simpa only [Function.comp_def, one_mul] using hh.comp_ofReal

theorem overlap_direction (hf : Entire f) (hg : Entire g) (d : ℂ) :
    HasDerivAt (fun t : ℝ => overlap (f (t*d)) (g (t*d)))
      (conj d * overlap (tangent f) (g 0) + d * overlap (f 0) (tangent g)) 0 := by
  simp only [overlap, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have hc : HasDerivAt (fun t : ℝ => conj (f (t*d) j)) (conj (tangent f j*d)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (directional (hf.derivative j) d)
  have h := hc.mul (directional (hg.derivative j) d)
  simp only [map_mul, Complex.ofReal_zero, zero_mul] at h
  exact h.congr_deriv (by ring)

theorem moving_derivative (hf : Entire f) (hg : Entire g) :
    wir (fun z => overlap (f z) (g z)) = overlap (f 0) (tangent g) := by
  have hr := (overlap_direction hf hg 1).deriv
  have hi := (overlap_direction hf hg I).deriv
  simp only [mul_one, map_one, one_mul] at hr
  rw [wir, hr, hi, Complex.conj_I]
  linear_combination (overlap (tangent f) (g 0) - overlap (f 0) (tangent g)) / 2 *
    Complex.I_sq

variable {M N : ℕ} {c₀ : SwitchCircuit Qubit M N}

def contraction (t : Plan c₀) (p : Bit) (z : ℂ) : ℂ :=
  ∑ y : CT, overlap (t.amp p 0 z y) (T t p *ᵥ t.amp p 1 z y)

theorem contraction_zero (t : Plan c₀) (p : Bit) (z : ℂ) :
    contraction t p z = 0 := by
  have he := trace_twice t (early p) false z (Matrix.single (p,1) (p,0) 1)
  simp only [Matrix.trace, Matrix.diag_apply, cross_single] at he
  simp only [contraction, marked]
  exact he

theorem contraction_derivative (t : Plan c₀) (p : Bit) :
    wir (contraction t p) =
      ∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ velocity t p 1 y) := by
  let f := fun z (j : CT × t.env) => t.amp p 0 z j.1 j.2
  let g := fun z (j : CT × t.env) => (T t p *ᵥ t.amp p 1 z j.1) j.2
  have hf : Entire f := fun j => amplitude_entire t p 0 j.1 j.2
  have hg : Entire g := fun j => ((amplitude_entire t p 1 j.1).apply (T t p)) j.2
  have he : contraction t p = fun z => overlap (f z) (g z) := by
    funext z
    simp only [contraction, overlap, Fintype.sum_prod_type, f, g]
  rw [he, moving_derivative hf hg, overlap, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [velocity, ← (amplitude_entire t p 1 y).tangent_apply]
  rfl

theorem first_zero (t : Plan c₀) (p : Bit) :
    ∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ velocity t p 1 y) = 0 := by
  rw [← contraction_derivative]
  simp [wir, contraction_zero]

end QuantumSwitch.Accuracy.Lower.FirstOrder
