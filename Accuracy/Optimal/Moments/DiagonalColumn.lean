import Accuracy.Optimal.Moments.FullColumn
import Accuracy.Optimal.Moments.CountMoment
import Accuracy.Optimal.Moments.PanelCost

/-! # Diagonal columns and the selected count -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

theorem cut_scalar {T : ℝ} (ht : 1 ≤ T) (hk : (k:ℝ) ≤ t) (s : ℕ) :
    (2*k + (s:ℝ))*s ≤ T^2 * (17*t^2 + 64*Real.exp (-t)*(1+1/T)^s) := by
  have h₀ : 0 < T := by linarith
  have hp : 1 ≤ (1+1/T)^s := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have he := pow_le_pow_left₀ (Real.exp_pos _).le
    (small_exp (by positivity : 0 ≤ 1/T) (by rw [div_le_iff₀ h₀,one_mul]; exact ht)) s
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by linarith : 0 < (1+1/T)^s)] at he
  have hs : (s:ℝ) ≤ 2*T*Real.log ((1+1/T)^s) := calc
    _ = 2*T*(s*(1/T/2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg s) hs 2
  rw [mul_pow] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (squared_log ((Nat.cast_nonneg k).trans hk) hp) (sq_nonneg _))
  have h₃ := (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2).trans
    (le_mul_of_one_le_left (sq_nonneg t) (one_le_pow₀ (n := 2) ht))
  nlinarith only [h₂,h₃,sq_nonneg ((s:ℝ)-k)]

theorem part_column [NeZero k] (c : Bit) (v : Words n (Data k) × X → ℂ) :
    Column.mass (basic n X c c) 1 v ≤ (2*k+(n:ℝ))*n*weight v := by
  have h := whole_column v
  rw [show Fintype.card (Data k) = 2*k by simp [Data,Bit],Nat.cast_mul,Nat.cast_ofNat] at h
  refine le_trans ?_ h
  simp only [Column.mass_succ,Column.mass_zero,Fintype.sum_prod_type,basic,Data]
  rw [Finset.sum_comm (f := fun i j => weight
    (letters n X (Matrix.single (c,i) (c,j) 1) *ᵥ v))]
  refine le_trans ?_ (Finset.single_le_sum (f := fun e : Bit => ∑ j, ∑ a, ∑ i,
    weight (letters n X (Matrix.single (a,i) (e,j) 1) *ᵥ v))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => weight_nonneg _) (Finset.mem_univ c))
  exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun a : Bit => ∑ i,
    weight (letters n X (Matrix.single (a,i) (c,j) 1) *ᵥ v))
    (fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _) (Finset.mem_univ c)

namespace Axes
variable (u : Axes k)

theorem cut_unit (s : Finset (Fin n)) (c e : Bit) (p : Fin k × Fin k) :
    u.readCut s X * u.transfer n X c e p =
      basic s.card (Other k s × X) c e p * u.readCut s X := by
  exact appendId_move ((u.rep n).intertwine
    (S := (homogeneous (Data k) s.card).right (Other k s)) (u.cut s) (u.cut_rep s)
    (Matrix.single (c,p.1) (e,p.2) 1))

theorem mass_diag [NeZero k] (c : Bit) (v : Tape k n × X → ℂ)
    {T : ℝ} (ht : 1 ≤ T) (hk : (k:ℝ) ≤ t) :
    Column.mass (u.transfer n X c c) 1 v ≤
      T^2 * (17*t^2 * weight v + 64*Real.exp (-t)*u.countWeight T v) := by
  have h : Column.mass (u.transfer n X c c) 1 v = ∑ s : Finset (Fin n),
      Column.mass (basic (k := k) s.card (Other k s × X) c c) 1 (u.readCut s X *ᵥ v) := by
    simp only [Column.mass_succ,Column.mass_zero]
    rw [Finset.sum_comm (f := fun s p =>
      weight (basic s.card (Other k s × X) c c p *ᵥ u.readCut s X *ᵥ v))]
    exact Finset.sum_congr rfl fun p _ => by
      simpa only [Matrix.mulVec_mulVec,u.cut_unit] using
        (u.readCut_total (u.transfer n X c c p *ᵥ v)).symm
  rw [h,← u.readCut_total v,countWeight,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => (part_column _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (cut_scalar ht hk s.card)
    (weight_nonneg _)).trans_eq (by ring)

end Axes

end QuantumSwitch.Accuracy.Optimal.Moments
