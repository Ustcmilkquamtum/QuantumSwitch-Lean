import Accuracy.Optimal.Moments.Rotate
import Accuracy.Optimal.Moments.PortionSize
import Accuracy.Optimal.Moments.IdleSide

/-! # Operator costs after sliding a probe through one letter -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem Near.dagger {G : CMatrix (Data k)} (h : Near ℓ G) : Near ℓ Gᴴ := by
  obtain ⟨B,D,rfl,hb,hb',hd⟩ := h
  exact ⟨Bᴴ,Dᴴ,by simp,hb.adj,by rwa [Matrix.l2_opNorm_conjTranspose],
    by rwa [Matrix.l2_opNorm_conjTranspose]⟩

namespace Couple
variable [NeZero k] (C : Couple k H) (hl : 1 ≤ ℓ) {G J : CMatrix (Data k)}

theorem tower_slide (s : Bool) (h : G*J = 1) (hJ : Near ℓ J) (hG : Near ℓ G)
    (X : Register) (a b : Bit) (r : Bool) :
    Product (C.alphabet hl) 1 (1024 * price k ℓ a b)
      (moveThrough ((C.side s).act J) ((C.side s).act G) ((C.side s).tower X a b r)) := by
  rw [WordAct.tower_turn _ _ h]
  have hp := price_nonneg k (by linarith : 0 < ℓ) a b
  refine Product.enlarge (b := 1024 * price k ℓ a b) (a := 4*(16*price k ℓ a b))
    (Product.groups ?_) (by linarith)
  intro c e
  have hh := hJ.price_change hG hl a b c e
  have ht := C.gridProduct hl X s c e r
  cases r with
  | false =>
    have h₁ := Product.wire_bound (A := C.alphabet hl) X (trans_le (portion J c a))
    have h₂ := Product.wire_bound (A := C.alphabet hl) X (trans_le (portion G b e))
    exact ((h₁.mul ht).mul h₂).enlarge (le_trans (le_of_eq (by ring)) hh)
  | true =>
    have h₁ := Product.wire_bound (A := C.alphabet hl) X (le_refl ‖portion G b e‖)
    have h₂ := Product.wire_bound (A := C.alphabet hl) X (le_refl ‖portion J c a‖)
    exact ((h₁.mul ht).mul h₂).enlarge (le_trans (le_of_eq (by ring)) hh)

theorem column_slide (s : Bool) (h : G*J = 1) (hJ : Near ℓ J) (hG : Near ℓ G)
    (X : Register) (a b : Bit) :
    Product (C.alphabet hl) 1 (1024 * price k ℓ a b)
      (moveThrough ((C.side s).act J) ((C.side s).act G) ((C.side false).column X a b)) := by
  have hp := price_nonneg k (by linarith : 0 < ℓ) a b
  cases s
  · rw [WordAct.column_turn _ _ h]
    refine Product.enlarge (b := 1024 * price k ℓ a b) (a := 4*(16*price k ℓ a b))
      (Product.groups ?_) (by linarith)
    intro c e
    have ht := Product.two_bound (A := C.alphabet hl) X (trans_le (portion J c a))
      (le_refl ‖portion G b e‖)
    exact (ht.mul (C.colProduct hl X c e)).enlarge (hJ.price_change hG hl a b c e)
  rw [C.idle_column h]
  exact (C.colProduct hl X a b).enlarge (by linarith)

theorem change (s : Bool) (h : G*J = 1) (hJ : Near ℓ J) (hG : Near ℓ G) :
    Change (C.alphabet hl) ((C.side s).act J) ((C.side s).act G) where
  right := by rw [WordAct.mul,h,WordAct.one]
  one := by
    intro Z Y d R hR
    change C.Array ℓ d R at hR
    cases hR with
    | grid X t a b r =>
      by_cases hs : t = s
      · subst t; exact C.tower_slide hl s h hJ hG X a b r
      have ht : t = !s := by cases t <;> cases s <;> simp_all
      rw [ht,C.idle_tower s h]
      exact (C.gridProduct hl X (!s) a b r).enlarge (by
        linarith [price_nonneg k (by linarith : 0 < ℓ) a b])
    | col _ a b => exact C.column_slide hl s h hJ hG _ a b
    | row X a b =>
      have hh : Jᴴ * Gᴴ = 1 := by rw [← Matrix.conjTranspose_mul,h,Matrix.conjTranspose_one]
      have hc := (C.column_slide hl s hh hG.dagger hJ.dagger Z a b).adj
      rw [moveThrough,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,lift_adj,lift_adj,
        WordAct.adj,WordAct.adj,Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc] at hc
      exact hc

end Couple

end QuantumSwitch.Accuracy.Optimal.Moments
