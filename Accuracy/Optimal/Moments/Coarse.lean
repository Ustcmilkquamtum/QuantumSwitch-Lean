import Accuracy.Optimal.Moments.Sorting

/-! # A finite bound before passing to uniform lengths -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def unmix (k : ℕ) (X : Register) (H : Type) :
    ((Fin k × H) × X) ≃ (more k X × H) :=
  ⟨fun u => ((u.1.1,u.2),u.1.2),fun u => ((u.1.1,u.2),u.1.2),fun _ => rfl,fun _ => rfl⟩

namespace WordAct
variable (R : WordAct (Data k) H)

theorem tower_coarse (X : Register) (a b : Bit) (r : Bool) :
    Bound (‖R.grid a b r‖^2) (R.tower X a b r) := by
  let f := unmix k X H
  have he (i j) : R.tower X a b r (f i) (f j) =
      (R.grid a b r ⊗ₖ (1 : CMatrix X)) i j := by
    change (1 : CMatrix X) i.2 j.2 * _ = _ * (1 : CMatrix X) i.2 j.2
    rw [mul_comm]
    rfl
  intro v
  rw [relabel_weight f f he]
  exact ((Bound.of_norm (R.grid a b r)).tensor_right _).trans_eq
    (by rw [show weight (v ∘ f) = weight v from weight_reindex f v])

theorem column_coarse (X : Register) (a b : Bit) :
    Bound (∑ i, ∑ j, ‖R.unit (a,i) (b,j)‖^2) (R.column X a b) := by
  intro v
  rw [R.column_weight,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (Bound.of_norm _).tensor_left v

end WordAct

namespace Couple

variable [NeZero k] (C : Couple k H)

theorem crude (hl : 1 ≤ ℓ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {X Y : Register} {a : ℝ} {T : Op H Y X},
      (C.alphabet hl).atom a T → Bound ((a*M)^2) T := by
  let I := Bool × Bit × Bit × Bool
  let f : I → ℝ := fun p => ‖(C.side p.1).grid p.2.1 p.2.2.1 p.2.2.2‖^2 +
    ∑ i, ∑ j, ‖(C.side false).unit (p.2.1,i) (p.2.2.1,j)‖^2
  obtain ⟨B,hB⟩ := Set.finite_range f |>.bddAbove
  let M := 1+|B|
  have hm : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have he (s : Bool) (c e : Bit) (r : Bool) : f (s,c,e,r) ≤ (price k ℓ c e * M)^2 := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.one_le (n := k))
    have hd : 1 ≤ price k ℓ c e :=
      one_le_mul_of_one_le_of_one_le hk (den_ge hl _ _)
    have h₁ := le_mul_of_one_le_left (zero_le_one.trans hm) hd
    apply (hB (Set.mem_range_self _)).trans
    have h₂ : B ≤ M := by unfold M; linarith [le_abs_self B]
    nlinarith only [h₁,hm,h₂]
  refine ⟨M,hm,?_⟩
  intro X Y a T hT
  change C.Array ℓ a T at hT
  cases hT with
  | grid _ s c e r =>
    exact ((C.side s).tower_coarse _ _ _ _).mono ((le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (he s c e r))
  | col _ c e =>
    exact ((C.side false).column_coarse _ _ _).mono
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (he false c e false))
  | row _ c e =>
    exact (((C.side false).column_coarse _ _ _).mono
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (he false c e false))).adjoint (sq_nonneg _)

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
