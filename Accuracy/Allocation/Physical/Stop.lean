import Accuracy.Allocation.Physical.SuffixTree

/-! # A stopped prefix and its still-adaptive continuation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

structure Stop (I : Type) (T X Y : Register) where
  R : Register
  front : Tape I X (T.tensor R)
  back : Suffix I (T.tensor R) Y

variable {I : Type} [Fintype I] [DecidableEq I] {T X Y D R : Register}

namespace Suffix

def action (F : Suffix I X Y) (Z : CMatrix (Pair I)) (s t : ℝ) : MatrixMap X Y :=
  F.total fun P => MatrixMap.ofKraus (P.amp (L Z) s t)

theorem action_apply (F : Suffix I X Y) (Z : CMatrix (Pair I)) (s t : ℝ) (ρ : CMatrix X) :
    action F Z s t ρ = process F Z s t ρ := by
  rw [action,Ensemble.total,LinearMap.sum_apply]
  rfl

end Suffix

namespace Stop

def bridge (P : Stop I T X Y) (Z : CMatrix (Pair I)) (s t : ℝ) (B : MatrixMap T T) :=
  (P.back.action Z s t).comp (MatrixMap.kron B (Channel.idChannel P.R).map)

def value (P : Stop I T X Y) (Z : CMatrix (Pair I)) (s t : ℝ) (B : MatrixMap T T)
    (ρ : CMatrix X) :=
  P.bridge Z s t B (P.front.value (L Z) s t ρ)

def pure (F : Suffix I (T.tensor R) Y) : Stop I T (T.tensor R) Y :=
  ⟨R,Tape.pure 1,F⟩

theorem value_pure (F : Suffix I (T.tensor R) Y) (Z : CMatrix (Pair I)) (s t : ℝ)
    (B : MatrixMap T T) (ρ : CMatrix (T × R)) :
    (pure F).value Z s t B ρ =
      F.process Z s t (MatrixMap.kron B (Channel.idChannel R).map ρ) := by
  simp only [pure,value,bridge,Tape.value_pure,Matrix.one_mul,Matrix.conjTranspose_one,
    Matrix.mul_one]
  exact Suffix.action_apply F Z s t (MatrixMap.kron B (Channel.idChannel R).map ρ)

def pre (P : Stop I T D Y) (K : Matrix D X ℂ) (n : ℕ) : Stop I T X Y :=
  ⟨P.R,P.front.pre K n,P.back⟩

theorem value_pre (P : Stop I T D Y) (K : Matrix D X ℂ) (n : ℕ) (Z : CMatrix (Pair I))
    (s t : ℝ) (B : MatrixMap T T) (ρ : CMatrix X) :
    (P.pre K n).value Z s t B ρ =
      P.value Z s t B (((s:ℂ)^n • K) * ρ * ((s:ℂ)^n • K)ᴴ) := by
  rw [value,pre,Tape.value_pre]; rfl

def burst (P : Stop I T (T.tensor R) Y) (C : Layout I T) (p : ℝ) :
    Stop I T (T.tensor R) Y :=
  ⟨P.R,P.front.burst C p,P.back⟩

theorem value_burst (P : Stop I T (T.tensor R) Y) (C : Layout I T) (p : ℝ)
    (Z : CMatrix (Pair I)) (s t : ℝ) (B : MatrixMap T T) (ρ : CMatrix (T × R)) :
    (P.burst C p).value Z s t B ρ =
      ∑ a : Letter I, P.value Z s t B
        ((((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R)) * ρ *
        (((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R))ᴴ) := by
  rw [value,burst,Tape.value_burst,map_sum]
  rfl

structure Valid (P : Stop I T X Y) (m : ℕ) : Prop where
  sound : P.back.Sound
  length : P.back.Each fun U => P.front.len + U.len = m

variable {m : ℕ}

theorem Valid.pre {P : Stop I T D Y} (h : P.Valid m) (K : Matrix D X ℂ) (n : ℕ) :
    (P.pre K n).Valid (m+n) := by
  refine ⟨h.sound,fun i => ?_⟩
  have hi := h.length i
  simp only [Stop.pre,Tape.pre,Tape.len] at *
  omega

theorem Valid.burst {P : Stop I T (T.tensor R) Y} (h : P.Valid m) (C : Layout I T)
    (p : ℝ) : (P.burst C p).Valid (m+1) := by
  refine ⟨h.sound,fun i => ?_⟩
  have hi := h.length i
  simp only [Stop.burst,Tape.burst,Tape.len] at *
  omega

end Stop

end QuantumSwitch.Accuracy.Allocation.Physical
