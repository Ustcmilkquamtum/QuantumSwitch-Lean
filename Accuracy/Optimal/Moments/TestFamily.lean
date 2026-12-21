import Accuracy.Optimal.Moments.Sorting
import Accuracy.Optimal.Moments.Slide
import Accuracy.Optimal.Moments.ColumnBound

/-! # The family of exponential probes on the two actions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

namespace Couple
variable (C : Couple k H)

def checks (ℓ : ℝ) (A : CMatrix H) : Prop :=
  (∃ G, Admissible ℓ G ∧ A = (C.side false).act G) ∨
  (∃ G, Tested ℓ G ∧ A = (C.side true).act G⁻¹)

theorem checks_one (hl : 1 ≤ ℓ) : C.checks ℓ 1 :=
  Or.inl ⟨1,Admissible.one (by linarith), (C.side false).one.symm⟩

variable [NeZero k] (hl : 1 ≤ ℓ)

theorem checks_move (G : CMatrix H) (hg : C.checks ℓ G) :
    ∃ J, Change (C.alphabet hl) J G := by
  rcases hg with ⟨g,⟨hn,j,hj,h⟩,rfl⟩|⟨g,hg,rfl⟩
  · exact ⟨_,C.change hl false (mul_eq_one_comm.mp h) hj hn⟩
  exact ⟨_,C.change hl true
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hg.pd hl).isUnit))
    (hg.near hl) (hg.near_inv hl)⟩

include hl in
theorem checks_grid (s : Bool) {G : CMatrix (Data k)} (h : Tested ℓ G) :
    C.checks ℓ ((C.side s).act G⁻¹) := by
  cases s
  · exact Or.inl ⟨_,Admissible.test h hl,rfl⟩
  exact Or.inr ⟨G,h,rfl⟩

include hl in
omit [NeZero k] in
theorem test_nn {v : X × H → ℂ} {B : ℝ} (hv : Fits (C.checks ℓ) v B) : 0 ≤ B :=
  (weight_nonneg v).trans (hv.start (C.checks_one hl))

theorem price_toll (_hl : 1 ≤ ℓ) (a b : Bit) (j : ℕ) (w B : ℝ) :
    (den ℓ a b)^2 * toll k j B w = (32*(j:ℝ)/k*price k ℓ a b)^2 *
      (w + Real.exp (64*k-j)*B) := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [price,toll,← mul_assoc (32*(j:ℝ)/k),div_mul_cancel₀ _ hk]
  ring

include hl in
theorem grid_satisfies (X : Register) (s : Bool) (a b : Bit) (r : Bool)
    {F : Sample k → CMatrix H} (h : Law (C.side s) F) :
    Satisfies k (C.checks ℓ) (price k ℓ a b) ((C.side s).tower X a b r) := by
  intro j B v hj hv
  let g := regroup k X H
  rw [WordAct.tower_weight,← price_toll hl]
  have he : weight (v ∘ g) = weight v := weight_reindex g v
  rw [← he]
  refine (h.left X).unified hl _ _ _ _ hj (he.le.trans (hv.start (C.checks_one hl))) ?_
  intro G hG
  have h₁ := hv _ (C.checks_grid hl s hG)
  rw [relabel_energy g (regroup_entry _ X)] at h₁
  exact h₁

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
