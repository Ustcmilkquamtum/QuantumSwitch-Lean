import Accuracy.Cut.Flags
import Accuracy.Cut.Probe

/-!
# The two wrong-flag matrices

Preparing a fixed flag on the full input dominates preparing it only on
one measurement outcome, in the positive order on the unnormalized
reference matrices. The two errors cost ε each.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T X Y I : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

theorem probe_add (D : CMatrix Y) (F G : MatrixMap X Y) (P : Matrix X I ℂ) :
    probe D (F+G) P = probe D F P + probe D G P := by
  ext
  simp [probe_entry,Matrix.mul_add]

theorem probe_add_left (D E : CMatrix Y) (F : MatrixMap X Y) (P : Matrix X I ℂ) :
    probe (D+E) F P = probe D F P + probe E F P := by
  ext
  simp [probe_entry,Matrix.add_mul]

structure UsesOnce (H : MatrixMap T T → MatrixMap X Y)
    (P : Matrix X I ℂ) (η : CMatrix (I × T)) : Prop where
  add : ∀ B C, H (B+C) = H B + H C
  positive : ∀ B, MatrixMap.IsCompletelyPositive B → MatrixMap.IsCompletelyPositive (H B)
  reset : ∀ u E, probe 1 (H (outcome u E)) P = pick E η

variable {H : MatrixMap T T → MatrixMap X Y}
    {P : Matrix X I ℂ} {η : CMatrix (I × T)} {ε : ℝ}

theorem UsesOnce.wrong (h : UsesOnce H P η) (u : T) {E : CMatrix T} (he : Good E)
    {F : CMatrix Y} (hf : 0 ≤ F)
    (hw : (probe F (H (certain u).map) P).trace.re ≤ ε) :
    traceNorm (probe F (H (outcome u E)) P) ≤ ε := by
  have h₁ := probe_nonneg hf (h.positive _ (outcome_cp u he.1)) P
  have h₂ := probe_nonneg hf (h.positive _ (outcome_cp u he.compl.1)) P
  rw [traceNorm_posSemidef_eq_trace_re _ h₁.posSemidef]
  rw [certain_eq u E he,show (binary u u E he).map = outcome u E + outcome u (1-E) from rfl,
    h.add,probe_add,Matrix.trace_add,Complex.add_re] at hw
  exact (le_add_of_nonneg_right (Complex.nonneg_iff.mp h₂.posSemidef.trace_nonneg).1).trans hw

theorem UsesOnce.effect (h : UsesOnce H P η) (u v : T) {E : CMatrix T} (he : Good E)
    {F : CMatrix Y} (hf : Good F) (ideal : CMatrix (I × T))
    (h₀ : (probe F (H (certain u).map) P).trace.re ≤ ε)
    (h₁ : (probe (1-F) (H (certain v).map) P).trace.re ≤ ε)
    (ho : traceNorm (probe F (H (binary u v E he).map) P - pick E ideal) ≤ 2 * ε) :
    traceNorm (pick E (η-ideal)) ≤ 4 * ε := by
  let H₀ := probe F (H (outcome u (1-E))) P
  let H₁ := probe (1-F) (H (outcome v E)) P
  have hw₀ : traceNorm H₀ ≤ ε := h.wrong u he.compl hf.1 h₀
  have hw₁ : traceNorm H₁ ≤ ε := h.wrong v he hf.compl.1 h₁
  have hb : probe F (H (binary u v E he).map) P =
      pick E η - H₁ + H₀ := by
    have hs : probe F (H (outcome v E)) P + H₁ = pick E η := by
      rw [← h.reset v]
      unfold H₁
      rw [← probe_add_left,add_sub_cancel]
    change probe F (H (outcome v E + outcome u (1-E))) P = _
    rw [h.add,probe_add, ← hs,add_sub_cancel_right]
  have hd : pick E (η-ideal) =
      (probe F (H (binary u v E he).map) P - pick E ideal) + (H₁-H₀) := by
    rw [hb,pick_sub]
    abel
  rw [hd]
  refine (traceNorm_add_le ..).trans ((add_le_add ho ((distance_triangle ..).trans
    (add_le_add hw₁ hw₀))).trans (by linarith))

end QuantumSwitch.Accuracy.Cut
