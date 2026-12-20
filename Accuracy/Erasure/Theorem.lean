import Accuracy.Erasure.Procedure

/-! # Response to the traceless part of the erasure effect -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

namespace Procedure

variable {T X Y : Register} {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  (V : ReferenceIsometry I T) (e : T) (c : Procedure I T X Y n) (P : Matrix X I ℂ)
  (U : ReferenceIsometry I Y)

/-- The pure vector before tracing out workspace, blocked by the
transmission/erasure pattern of the rectangular experiment. -/
def blocks (K L : CMatrix I) :
    View I Y (fun _ : times (c.square V) => (c.square V).env)
      (fun j => (path (c.square V) j).m) :=
  fun j => sheet fun z => history V e K L c j z * P

theorem records_eq (K L : CMatrix I) :
    records V e (c.square V) P K L = blocks V e c P K L := by
  unfold records blocks
  simp_rw [history_eq]

/-- The tests on the dephased private reduction and the two orthogonal
components of the pure physical vector. No polynomial, degree, count,
or regularity assumptions on the amplitudes have to be supplied. -/
def Tests (c₀ ε : ℝ) : Prop :=
  ∀ K : CMatrix I, IsUnit K → (1 - Kᴴ * K).PosDef →
    1 - Kᴴ * K ≤ (1/4 : ℝ) • (1 : CMatrix I) →
      let E := 1 - Kᴴ * K
      let N := blocks V e c P K (CFC.sqrt E)
      (∑ j, traceNorm (decouple (hidden (N j)))) ≤ c₀ * Real.sqrt ε ∧
      (∑ j, mass (applyOut (Code.perp U) (N j))) ≤ E.trace.re / Fintype.card I + c₀ * ε ∧
      (∑ j, mass (applyOut U.matrixᴴ (N j) -
          projection K (applyOut U.matrixᴴ (N j)))) ≤ c₀ * ε

/-- The statement uses a fixed matricization of the initial vector on
workspace and Bell reference, allowing a selected outcome before all
calls. Orthogonality of the visible erasure flag is not required for
this implication, so it also covers the prescribed orthogonal case. -/
theorem lower [Nonempty I] {c₀ ε : ℝ} (hk : 2 ≤ Fintype.card I)
    (hw : 1/3 ≤ mass P) (hw' : mass P ≤ 1) (hε : 0 < ε) (he : ε ≤ threshold c₀)
    (h : Tests V e c P U c₀ ε) :
    rate c₀ * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  apply physical_lower V e (c.square V) P U hk hw hw' hε he
  unfold Physical
  simp_rw [records_eq]
  exact h

end Procedure

/-- A.S2.1. Both positive constants are fixed before the dimensions,
budget, operations and the selected initial state. -/
theorem score (c₀ : ℝ) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I],
      2 ≤ Fintype.card I → ∀ {T X Y : Register} (V : ReferenceIsometry I T) (e : T),
      Outside V e → ∀ {m n : ℕ} (c : Procedure I T X Y m), m ≤ n →
      ∀ (P : Matrix X I ℂ) (U : ReferenceIsometry I Y), 1/3 ≤ mass P → mass P ≤ 1 →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → c.Tests V e P U c₀ ε →
        a * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  refine ⟨rate c₀, threshold c₀, rate_pos _, threshold_pos _, ?_⟩
  intro I _ _ _ hk T X Y V e _ m n c hmn P U hw hw' ε hε he h
  exact (c.lower V e P U hk hw hw' hε he h).trans (Nat.cast_le.mpr hmn)

end QuantumSwitch.Accuracy.Erasure
