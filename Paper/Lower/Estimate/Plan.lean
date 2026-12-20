import Paper.Lower.Estimate.ScalarForm
import Paper.Lower.Flags
import Paper.Lower.Pattern.Fixed

/-!
# The common schedule and its two polynomial families
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {T : Register} {R I : Type} {q n : ℕ}

/-- A single comb and schedule shared by all noise levels and all draws. -/
structure Plan (T : Register) (R : Type) (q n : ℕ) where
  c : Comb T T.controlled T.controlled n
  ρ : R ↪ T × T
  A : Finset (Fin n)
  B : Finset (Fin n)
  disjoint : Disjoint A B
  cover : A ∪ B = Finset.univ
  a : A.card ≤ q
  b : B.card ≤ q

abbrev Mask (n : ℕ) := Finset (Fin n)

variable [Fintype R] (W V : StiefelArray T R)

def D₀ [Fintype I] (P : I → Coeffs T R) : ℝ :=
  ∑ o, ∑ i, ∑ j, ‖Haar.factor T R * Haar.defect0 (P o) W V i j‖^2

def D₁ [Fintype I] (P : I → Coeffs T R) : ℝ :=
  ∑ o, ∑ i, ∑ j, ‖Haar.factor T R * Haar.defect1 (P o) W V i j‖^2

def cross : ℝ := ((gram0 W V * gram1 W V).trace).re / (Fintype.card R : ℝ)^2

def orderMass [DecidableEq R] : ℝ := ‖order0 W V‖^2 + ‖order1 W V‖^2

namespace Plan

variable (L : Plan T R q n) [Nonempty T]

def model (s : Mask n) (l : Fin 2) : Records L.c → Coeffs T R :=
  F L.c L.ρ (L.A \ s) (L.B \ s) (all T n).family (probe T) l

omit [Fintype R] [Nonempty T] in
theorem disjoint_mask (s : Mask n) : Disjoint (L.A \ s) (L.B \ s) :=
  L.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset

theorem hom (s : Mask n) (l : Fin 2) (o : Records L.c) (a b : T) :
    Haar.BiHom (L.A \ s).card (L.B \ s).card (L.model s l o a b) :=
  F_hom _ _ _ _ _ _ _ (L.disjoint_mask s) o a b

theorem bounded (s : Mask n) (l : Fin 2) (W V : StiefelArray T R)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    ∑ o, ∑ a, ∑ b, ‖bvalue W V (L.model s l o a b)‖^2 ≤ 1 :=
  Flags.bounded L.c l L.ρ L.A L.B (probe T) W V s (probe_weight T) hw hv

def defect (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  D₀ W V (L.model s 0) + D₁ W V (L.model s 1)

def signal (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  2 * (∑ o, ∑ i, ∑ j, conj (v1 (L.model s 1) W V o i j) *
    v0 (L.model s 0) W V o i j).re

def reversal (s : Mask n) (W V : StiefelArray T R) : ℝ :=
  let G := filling L.ρ (L.A \ s) (L.B \ s) (all T n).family W V
  reversed L.c G (probe T) 0 (L.A \ s) (L.B \ s) +
  reversed L.c G (probe T) 1 (L.B \ s) (L.A \ s)

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
