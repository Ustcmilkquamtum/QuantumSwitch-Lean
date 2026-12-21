import Accuracy.Optimal.Moments.Magnitude
import Accuracy.Lower.Sharp.Grid

/-! # The top Fourier mode of a noncommutative product -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Lower Lower.Frame Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {m N : ℕ} (A B : CMatrix I)

def circular (z : ℂ) := A + conj z ^2 • B

theorem top_sum (p : ℕ) (hp : p+2*m < N) :
    ∑ i ∈ Finset.range N, conj (Sharp.point N i)^p • (circular A B (Sharp.point N i))^m =
      if p = 0 then (N:ℂ) • A^m else 0 := by
  induction m generalizing p with
  | zero =>
    simp only [pow_zero]
    rw [← Finset.sum_smul]
    by_cases h : p = 0
    · simp [h]
    have hv := Sharp.vanish (Nat.pos_of_ne_zero h) (show p < N by omega)
    simp only [← map_pow,← map_sum,hv,map_zero,zero_smul,ite_eq_right h]
  | succ m ih =>
    have he (z : ℂ) : conj z ^p • circular A B z ^(m+1) =
        A * (conj z ^p • circular A B z ^m) +
        B * (conj z ^(p+2) • circular A B z ^m) := by
      rw [pow_succ',show circular A B z = A + conj z ^2 • B by rfl,add_mul,
        Matrix.smul_mul,smul_add,smul_smul,Matrix.mul_smul,Matrix.mul_smul,pow_add]
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Matrix.mul_sum,← Matrix.mul_sum,
      ih p (by omega),ih (p+2) (by omega),ite_eq_right (show p+2 ≠ 0 by omega),mul_zero,add_zero]
    split <;> simp [pow_succ']

omit [DecidableEq I] in
theorem mag_sum {T : Type} (s : Finset T) (v : T → I → ℂ) :
    mag (∑ i ∈ s, v i) ≤ ∑ i ∈ s, mag (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t _ hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (mag_add _ _).trans (add_le_add_right ih _)

theorem top_mode (T : Matrix J I ℂ) (v : I → ℂ) {b : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → mag (T *ᵥ circular A B z ^m *ᵥ v) ≤ b) :
    mag (T *ᵥ A^m *ᵥ v) ≤ b := by
  let n := 2*m+1
  have hs := top_sum A B (m := m) (N := n) 0 (by unfold n; omega)
  simp only [pow_zero,one_smul,ite_true] at hs
  have hn : (0:ℝ) < n := by unfold n; positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← show ‖(n:ℂ)‖ = (n:ℝ) by simp,← mag_scale,← Matrix.mulVec_smul,
    ← Matrix.smul_mulVec,← hs,Matrix.sum_mulVec,Matrix.mulVec_sum]
  refine (mag_sum _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h _ (Sharp.point_norm n i))

end QuantumSwitch.Accuracy.Optimal.Moments
