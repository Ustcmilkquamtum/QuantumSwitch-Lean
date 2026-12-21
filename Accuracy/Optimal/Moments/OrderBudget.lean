import Accuracy.Optimal.Moments.ReadCost
import Accuracy.Optimal.Moments.HighMass

/-! # Choosing a proportional moment and paying once for all directions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

def mesh (A : ℝ) := ⌈2*window A+16⌉₊
def cutoff (A : ℝ) := (324:ℝ)^(4*mesh A) * readRate A^2

theorem readRate_ge (ha : 1 ≤ A) : 1 ≤ readRate A :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha)
    (one_le_pow₀ (headroom_ge ha))

theorem cutoff_ge (ha : 1 ≤ A) : 1 ≤ cutoff A :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (readRate_ge ha))

structure OrderBudget (A : ℝ) (k m : ℕ) : Prop where
  enough : k ≤ 4*mesh A * m
  inside : 4*(m+1) ≤ k
  trimmed : 7*(m+1)+2 ≤ k
  rate : window A*(((m+1)+(m+1):ℕ):ℝ) ≤ k

omit [NeZero k] in
theorem choose_order (ha : 1 ≤ A) (hk : 4*mesh A ≤ k) : ∃ m, OrderBudget A k m := by
  have h₀ : 2*window A+16 ≤ (mesh A:ℝ) := Nat.le_ceil _
  have h₁ : 16 ≤ mesh A := by
    exact_mod_cast (show (16:ℝ) ≤ mesh A by linarith [window_ge ha])
  have hd : 0 < mesh A := by omega
  have hv : 4 ≤ k / mesh A := (Nat.le_div_iff_mul_le hd).mpr hk
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k / mesh A ≠ 0 by omega)
  have hq := Nat.div_add_mod k (mesh A)
  have hr := Nat.mod_lt k hd
  rw [hm,Nat.succ_eq_add_one] at hq
  have h₄ : mesh A * (m+1) ≤ k := by omega
  have h₅ := (Nat.mul_le_mul_right (m+1) h₁).trans h₄
  refine ⟨m,?_,by omega,by omega,?_⟩
  · rw [Nat.mul_add,Nat.mul_one] at hq
    have hh : mesh A ≤ mesh A*m := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    omega
  have hy : (mesh A:ℝ)*(m+1) ≤ k := by exact_mod_cast h₄
  push_cast
  linarith only [hy,mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (m:ℝ)+1 by positivity),
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

omit [NeZero k] in
theorem net_price (ho : OrderBudget A k m) :
    (9:ℝ)^(2*k) * symDimension k (m+1) ≤ ((324:ℝ)^(4*mesh A))^m := by
  have hx : symDimension k (m+1) ≤ (2:ℝ)^(2*k) := by
    unfold symDimension
    have hm := ho.inside
    exact_mod_cast (Nat.choose_le_two_pow (k+(m+1)-1) (m+1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k+(m+1)-1 ≤ 2*k by omega))
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [← mul_pow,pow_mul,← pow_mul (324:ℝ)]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) ho.enough

end QuantumSwitch.Accuracy.Optimal.Moments
