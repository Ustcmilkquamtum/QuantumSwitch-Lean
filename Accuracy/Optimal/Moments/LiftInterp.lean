import Accuracy.Optimal.Moments.Bundle

/-! # Column interpolation with arbitrary unresolved spectator systems -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {F : Type} [Fintype F] [DecidableEq F] {R : CMatrix (Tape k q)}

omit [NeZero k] in
theorem Interpolates.lifted (h : Interpolates R B) (hne : c ≠ e) (hv : weight v = 1)
    (Z : CMatrix (Fin k)) (hm : m ≤ k) (hr : 0 < r) (ξ : X × F × Tape k q → ℂ) :
    Column.mass (bundle q X F c e v Z) 1 (stow X F R *ᵥ ξ) ≤
      (r + m*(B*k*load q k*‖Z‖^2)) * weight (stow X F R *ᵥ ξ) +
        Column.mass (bundle q X F c e v Z) (m+1) (stow X F R *ᵥ ξ) / r^m := by
  unfold bundle
  rw [mass_stow,mass_stow,weight_prod,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [weight_prod,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [stow_at]
  exact h c e hne v hv Z m hm r hr _

omit [NeZero k] in
theorem bundle_comm (hne : c ≠ e) (q : ℕ) (X : Register) (F : Type) [Fintype F] [DecidableEq F]
    (v : Fin k → ℂ) (Z : CMatrix (Fin k)) (i j : Fin k) :
    Commute (bundle q X F c e v Z i) (bundle q X F c e v Z j) := by
  unfold Commute SemiconjBy bundle
  rw [← stow_mul,← stow_mul,(symbol_comm q hne v Z i j).eq]

theorem bundle_rough (hne : c ≠ e) (hv : weight v = 1) (Z : CMatrix (Fin k))
    (m : ℕ) (ξ : X × F × Tape k q → ℂ) :
    Column.mass (bundle q X F c e v Z) m ξ ≤
      (k*((q:ℝ)*‖Z‖)^2)^m * weight ξ := by
  induction m generalizing ξ with
  | zero => simp
  | succ m ih =>
    have hh (i : Fin k) := (ih _).trans
      (mul_le_mul_of_nonneg_left
        (stow_bound (X := X) (F := F) ((Bound.of_norm _).mono
          (pow_le_pow_left₀ (norm_nonneg _) (symbol_bound q hne hv Z i) 2)) ξ)
        (by positivity))
    rw [Column.mass_succ]
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    ring

end QuantumSwitch.Accuracy.Optimal.Moments
