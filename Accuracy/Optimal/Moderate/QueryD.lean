import Accuracy.Optimal.Moderate.Oracle
import Accuracy.Lower.Frame.Gram
import Accuracy.Optimal.Moderate.Horizontal

/-! # Frame derivative of the rare answer channel -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} [NeZero k]

def rawSlope (G : Geometry k) (p : ℝ) (V : Basis k) (c d : Bit) (r : Pair k) : Oracle k :=
  Sum.elim (fun e => Matrix.of fun y u =>
    if u.1 = 1 ∧ d = u.2.1 then
      bell k * (out V c r.1 y * active G.L p u r.2 e)
    else 0) (fun _ => 0)

def tangent (G : Geometry k) (p : ℝ) (V : Basis k) (c d : Bit) (l : Pair k) : Oracle k :=
  ∑ r, traceless k r l • rawSlope G p V c d r

theorem query_entry (G : Geometry k) (p : ℝ) (c d : Bit) (i j : Fin k)
    (e : Private k) (y u : Target k) :
    Haar.HasD (c,i) (d,j) (fun V : Basis k => query G.L p V e y u)
      (fun V => rawSlope G p V c d (i,j) e y u)
      (fun V => rawSlope G p V d c (j,i) e y u) := by
  rcases e with e | e
  · by_cases hs : u.1 = 1
    · by_cases ht : y.1 = 2
      · simp [display, hs, out, ht, column, rawSlope]
        have h := (Haar.HasD.sum Finset.univ (fun r _ =>
          (Haar.HasD.entry (c,i) (d,j) y.2 (u.2.1,r)).mul_const
            (active G.L p u r e))).const_mul (bell k)
        apply h.congr
        · intro V
          by_cases hd : d = u.2.1 <;> simp [hd, ite_mul]
        · intro V
          by_cases hc : c = u.2.1 <;> simp [hc, ite_mul]
      · simp [rawSlope, display, hs, ht, out]
        exact Haar.HasD.const _ _ _
    · simp [rawSlope, display, hs]
      exact Haar.HasD.const _ _ _
  · exact Haar.HasD.const _ _ _

theorem raw_pair (G : Geometry k) {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (c d : Bit)
    (r : Pair k) (u v : Target k) :
    (∑ e, ∑ y, conj (query G.L p V e y u) * rawSlope G p V c d r e y v) =
      if u.1 = 1 ∧ c = u.2.1 ∧ v.1 = 1 ∧ d = v.2.1 ∧ u.2.2 = v.2.2 then
        p * trUnit r else 0 := by
  rw [Fintype.sum_sum_type]
  by_cases hv : v.1 = 1 ∧ d = v.2.1
  · simp only [rawSlope, hv, Matrix.of_apply, ite_true, and_true, query_left, Sum.elim_inl,
      Sum.elim_inr,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    rw [simple_pair (bell k) (display V u) (out V c r.1) (active G.L p u)
      (active G.L p v r.2) r.1, conj_bell, bell_sq]
    rcases u with ⟨s,a,x⟩
    rcases v with ⟨t,b,y⟩
    obtain ⟨rfl,rfl⟩ : t = 1 ∧ d = b := hv
    fin_cases s <;> simp [display]
    by_cases h : c = a
    · subst a
      simp [active_pair, coeff_sq hp, trUnit, ite_and, mul_ite,mul_comm]
    · simp [h, Ne.symm h]
  · simp [rawSlope, hv, ← and_assoc]


theorem tangent_zero (G : Geometry k) {p : ℝ} (hp : 0 ≤ p)
    (V : Basis k) (c d : Bit) (l : Pair k) :
    innerStep (T := Wire k) (query G.L p V) (tangent G p V c d l) = 0 := by
  have he (u v : Target k) :
      ∑ r, traceless k r l *
        (∑ e, ∑ y, conj (query G.L p V e y u) * rawSlope G p V c d r e y v) = 0 := by
    simp only [raw_pair G hp]
    split
    · simp only [Fintype.sum_prod_type,trUnit,mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true,← Finset.sum_mul,traceless_diag,zero_mul]
    · simp
  ext u v
  have hv (e : Private k) : tangent G p V c d l e =
      ∑ r, traceless k r l • rawSlope G p V c d r e := by
    simp only [tangent, Finset.sum_apply, Pi.smul_apply]
  simp only [innerStep,hv,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.zero_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl] using he u v

end QuantumSwitch.Accuracy.Optimal.Moderate
