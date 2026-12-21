import Accuracy.Optimal.Precision.WeightedZero
import Accuracy.Optimal.Precision.Close

/-!
# Transferring a private potential to the actual moment chain

The auxiliary side of this statement refers only to the memory
instruments and the metric. In particular its hypotheses do not
depend on the padded adaptive circuit, the Haar frames or its probe.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {q : ℕ} {C : Circuit k K (2*q)}

namespace Recording

variable (R : Recording k K q) (G : Geometry k) (d : R.live 0)

structure Budget (u : Axes k) (η H : ℝ) where
  value : ∀ t, CMatrix (R.live t)
  mid : ∀ s, CMatrix (R.mid s)
  lower : ∀ t, 1 ≤ value t
  start : (value 0 d d).re ≤ Real.exp (H*η)
  test : ∀ s, Iso.back (R.A s) ((1 + η • u.select) ⊗ₖ mid s) ≤
    (1 : CMatrix (Env k K)) ⊗ₖ value s.castSucc
  pass : ∀ s, Iso.back (R.B s) (value s.succ) =
    (1 : CMatrix (Env k K)) ⊗ₖ mid s
  cross : ∀ s (i j : Data k), i.1 ≠ j.1 → ∀ m n, ∃ D : CMatrix (Pair k),
    part (Iso.back (R.A s) (u.unitOp i j ⊗ₖ mid s)) m n =
      effective (G.Rᴴ * move i.1 j.1 D * G.R)

def HasBudget (A : ℝ) : Prop :=
  ∀ (u : Axes k) (η : ℝ), 0 < η → η ≤ 1/A →
    Nonempty (R.Budget G d u η (A*k*load q k))

variable {X Y E : Register} (P : Deck (Device k K) X Y E q)

theorem start_value (v : P.live 0 → ℂ) (W : CMatrix (R.live 0)) :
    overlap (R.start P d v) (((1 : CMatrix (P.live 0)) ⊗ₖ W) *ᵥ R.start P d v) =
      overlap v v * W d d := by
  simp [overlap,start,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    apply_ite (starRingEnd ℂ),mul_ite,Finset.sum_mul,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [NeZero k] [NeZero K] (S : Experiment C) (O : Angles k K)
  (F : Frames k K) (p : Trial K)

theorem controlled {A : ℝ} (h : R.HasBudget G d A) :
    (R.chain S.deck G O F (S.start R d p)).Controlled A := by
  intro u V η hη hη'
  obtain ⟨B⟩ := h u η hη hη'
  refine ⟨{ value := fun t => (1 : CMatrix (S.deck.live t)) ⊗ₖ B.value t
            lower := fun t => Iso.extra_lower (B.lower t)
            start := ?_
            step := ?_
            cross := ?_ }⟩
  · have hs := R.start_value d S.deck (S.deck.first *ᵥ input k p) (B.value 0)
    have hw : weight (S.deck.first *ᵥ input k p) = 1 :=
      (iso_weight S.deck.first_iso _).trans (initial_weight _ _ _)
    rw [overlap_self,hw,Complex.ofReal_one,one_mul] at hs
    exact (congrArg Complex.re hs).le.trans B.start
  · exact fun s => (S.deck.gate s).interaction_le (boxA_iso G O {F with VA := V})
      (boxB_iso F) (B.test s) (B.pass s)
  · exact fun s i j hij => (S.deck.gate s).interaction_zero (boxB_iso F)
      (silent_A G O {F with VA := V} _ hij (B.cross s i j hij)) (B.pass s)

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
