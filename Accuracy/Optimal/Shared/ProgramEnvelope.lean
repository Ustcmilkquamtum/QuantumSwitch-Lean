import Accuracy.Optimal.Shared.ProgramTail

/-!
# A pointwise quadratic bound for the surviving symbol

This stronger version of the tail estimate can be integrated directly
against a prefix. Only scalar exponential moments enter the right side.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

theorem scalar_envelope {m τ b : ℝ} (hm : 0 < m) (ht : 0 < τ) (hb : 0 ≤ b) :
    b^2 ≤ (16*m/τ)^2 * Real.exp (τ*b/(8*m)) := by
  let t := τ*b/(16*m)
  have hx : 0 ≤ t := by unfold t; positivity
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hf := pow_le_pow_left₀ hx he 2
  have h : t+t = τ*b/(8*m) := by unfold t; ring
  rw [sq (Real.exp t),← Real.exp_add,h] at hf
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hf (sq_nonneg (16*m/τ)))
  rw [← mul_pow]
  congr 1
  unfold t
  field_simp

variable {G T : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype T] [DecidableEq T] [Nonempty T] {R : ℕ}
    {Z : CMatrix (G × T)} {D Q : G → CMatrix T} {τ η A : ℝ}

omit [Nonempty T] in
theorem survivor_witness (hz : 0 ≤ Z)
    (hq : ∀ g, IsStarProjection (Q g)) (he : ∀ g, D g * Q g = 0)
    (ht : 0 < τ) (β : ℝ) (hb : 0 < ‖blocks Q * Z * blocks Q‖) :
    ∃ g, ¬ τ • diagBlock Z g - β • D g ≤
      (τ * ‖blocks Q * Z * blocks Q‖ / (2 * Fintype.card G)) • (1 : CMatrix T) := by
  by_contra! hn
  let b := ‖blocks Q * Z * blocks Q‖
  have hg : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hle := compressed_norm hz hq
    (show 0 ≤ τ*b/(2*Fintype.card G)/τ by unfold b; positivity)
    (fun g => survivor_upper (by unfold b; positivity) (hq g) (he g) (program_upper ht (hn g)))
  have h : (Fintype.card G : ℝ) * (τ*b/(2*Fintype.card G)/τ) = b/2 := by field_simp
  rw [h] at hle
  change b ≤ b/2 at hle
  change 0 < b at hb
  linarith

def scoreSum (F : RowRule T (Fintype.card T+1)) (R : ℕ) (τ η : ℝ)
    (Z : CMatrix (G × T)) (D : G → CMatrix T) : ℝ :=
  ∑ g, ∑ j, F.weight j * Real.exp (τ * realForm (diagBlock Z g) (F.sample j) -
    4 * η * R * realForm (D g) (F.sample j))

omit [DecidableEq G] [Nonempty G] [Nonempty T] in
theorem scoreSum_nonneg (F : RowRule T (Fintype.card T+1)) (R : ℕ) (τ η : ℝ)
    (Z : CMatrix (G × T)) (D : G → CMatrix T) : 0 ≤ scoreSum F R τ η Z D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (F.weight_nonneg _) (Real.exp_pos _).le

theorem program_envelope (F : RowRule T (Fintype.card T+1)) (hz : 0 ≤ Z)
    (hd : ∀ g, 0 ≤ D g) (hc : ∀ g, (D g).trace.re ≤ Fintype.card T)
    (hq : ∀ g, IsStarProjection (Q g)) (he : ∀ g, D g * Q g = 0)
    (hr : Fintype.card T ≤ R) (ht : 0 < τ) (ha : 0 ≤ η) (hb : η ≤ 1/4) (hA : 0 ≤ A) :
    ‖blocks Q * Z * blocks Q‖^2 ≤
      ((8 * Fintype.card G / τ) * (A+5) * R)^2 +
        (16 * Fintype.card G / τ)^2 * Real.exp (-(A+1)*R) * scoreSum F R τ η Z D := by
  let m : ℝ := Fintype.card G
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos (α := G)
  let b := ‖blocks Q * Z * blocks Q‖
  have hp : 0 ≤ b := norm_nonneg _
  by_cases hx : b ≤ (8*m/τ) * (A+5) * R
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hp hx 2)
      (mul_nonneg (by positivity) (scoreSum_nonneg _ _ _ _ _ _))
  have hx' : (8*m/τ) * (A+5) * R < b := lt_of_not_ge hx
  obtain ⟨g,hg⟩ := survivor_witness hz hq he ht (4*η*R)
    (show 0 < b by exact (show 0 ≤ (8*m/τ)*(A+5)*R by positivity).trans_lt hx')
  let B := τ • diagBlock Z g - (4*η*R) • D g
  have hB : B.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (smul_nonneg ht.le (diagBlock_nonneg hz g))).isHermitian.sub
      (Matrix.nonneg_iff_posSemidef.mp
        (smul_nonneg (show 0 ≤ 4*η*R by positivity) (hd g))).isHermitian
  have hl : Real.exp ((τ*b/(2*m) - R)/2 - 3 * Fintype.card T) ≤ scoreSum F R τ η Z D := by
    have hw := F.dominates hB (program_trace (diagBlock_nonneg hz g) (hc g) ht.le ha hb R) hg
    simp only [B,realForm_smul,realForm_sub] at hw
    refine hw.trans ?_
    unfold scoreSum
    refine Finset.single_le_sum (f := fun i => ∑ j, F.weight j * Real.exp
      (τ * realForm (diagBlock Z i) (F.sample j) - 4*η*R*realForm (D i) (F.sample j)))
        ?_ (Finset.mem_univ g)
    exact fun a _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (F.weight_nonneg _) (Real.exp_pos _).le
  refine le_add_of_nonneg_of_le (sq_nonneg _) ((scalar_envelope hm ht hp).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have hj : (A+5)*R ≤ τ*b/(8*m) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp at hx'
    linarith
  have hi : τ*b/(2*m) = 4*(τ*b/(8*m)) := by ring
  have hk : (Fintype.card T : ℝ) ≤ R := by exact_mod_cast hr
  linarith

end QuantumSwitch.Accuracy.Optimal.Shared
