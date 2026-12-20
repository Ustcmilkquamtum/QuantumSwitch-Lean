import Accuracy.Score.Polar.Lower
import Accuracy.Erasure.Theorem

/-!
# Draft 2, S2.1 from the smooth physical density

Reapply the extraction of homogeneous coefficients in Cut.Measurements
to the new score estimate. The final theorem has exactly the type of
Erasure.score. In particular the experiment supplies all polynomial,
counting and mass hypotheses. The caller supplies the three tests alone.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) [Fintype J] {W : J → Register} {m q : J → ℕ}
  {n : ℕ} {w c ε : ℝ}

/-- The same cut measurements now feed the smooth density route. -/
theorem lower_density [Nonempty I] (N : CMatrix I → CMatrix I → View I T W m)
    (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c)
    (hq : ∀ j, q j ≤ n) (h : Polynomial N q)
    (hh : ∀ p, 0 < p → p ≤ 1/8 → ∀ K L, Test p K L → Measurements V w c ε p n K L (N K L)) :
    rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  choose H hH using extract V N h
  let D : Family I := { J := J, B := fun j => T × W j, m := m, q := q, F := H }
  apply Score.Polar.lower D (fun j => (W j).basis) hk hw hw' hε he
  refine ⟨hq, ?_⟩
  intro p hp hp' K L ht
  have htest := hh p hp hp' K L ht
  have hk' : 0 < (code K).trace.re := by linarith [code_trace_sum ht, (code_trace ht).2]
  let U : D.Success (fun j => (W j).basis) := fun j => applyOut V.matrixᴴ (N K L j)
  have hf (j : J) : D.record K L j = hidden (applyOut (Code.perp V) (N K L j)) := by
    change Score.failure (H j) K L = _
    ext ⟨i,z⟩ ⟨i',z'⟩
    simp [Score.failure, recordState, hidden, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hH]
  have hs (j : J) : D.total (fun j => (W j).basis) K L U j = hidden (N K L j) := by
    rw [Family.total, hf]
    exact hidden_split V (N K L j)
  refine ⟨U, ?_⟩
  constructor
  · simpa only [hs] using htest.weight
  · simp only [hs]
    exact htest.count
  · simpa only [hs] using htest.decoupled
  · simp only [hf,off_trace]
    simpa only [view, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] using htest.outside
  · change ∑ j, mass (applyOut V.matrixᴴ (N K L j) -
      projection K (applyOut V.matrixᴴ (N K L j))) ≤ _
    simp only [gap_trace V hk']
    simpa only [view, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] using htest.parallel

end QuantumSwitch.Accuracy.Cut

namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

/-- The uniform statement for arbitrary rectangular queries and selected
initial mass, with both constants chosen before the physical experiment. -/
theorem score_by_density (c₀ : ℝ) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I],
      2 ≤ Fintype.card I → ∀ {T X Y : Register} (V : ReferenceIsometry I T) (e : T),
      Outside V e → ∀ {m n : ℕ} (c : Procedure I T X Y m), m ≤ n →
      ∀ (P : Matrix X I ℂ) (U : ReferenceIsometry I Y), 1/3 ≤ mass P → mass P ≤ 1 →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → c.Tests V e P U c₀ ε →
        a * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  refine ⟨rate c₀, threshold c₀, rate_pos _, threshold_pos _, ?_⟩
  intro I _ _ _ hk T X Y V e _ m n c hmn P U hw hw' ε hε he h
  refine le_trans ?_ (Nat.cast_le.mpr hmn)
  have htests : Physical V e (c.square V) P U c₀ ε := by
    unfold Physical
    simp_rw [Procedure.records_eq]
    exact h
  exact Cut.lower_density U (records V e (c.square V) P) hk hw hw' hε he
    (records_degree (c.square V)) (records_poly V e (c.square V) P)
    (fun _ hp hq _ _ => physical_tests V e (c.square V) P U hw' htests hp hq)

end QuantumSwitch.Accuracy.Erasure
