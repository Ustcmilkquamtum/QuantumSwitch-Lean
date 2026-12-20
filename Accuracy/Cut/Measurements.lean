import Accuracy.Cut.Polynomial
import Accuracy.Cut.Sheet
import Accuracy.Cut.Effect
import Accuracy.Score.Lower

/-!
# From physical tests at a cut to the score obstruction

The estimates are on the actual private and visible reductions. The
polynomial coefficients appearing in the analytical score lemma are
constructed from the amplitudes, including the orthogonal complement.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {T I J : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T)

theorem good_off : Good (off V) := by
  exact good_one.tensor (good_projection (Code.perp_adjoint V) (Code.perp_idem V))

theorem good_gap {K : CMatrix I} (hK : 0 < (code K).trace.re) : Good (gap V K) := by
  apply Good.compress (good_projection (projector_adjoint K) (projector_square hK)).compl
  apply opNorm_le_one_of_isometry
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, V.isometry,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

variable [Fintype J] {W : J → Register} {m q : J → ℕ}
  {n : ℕ} {w c ε : ℝ}

abbrev View (I T : Type) (W : J → Register) (m : J → ℕ) :=
  ∀ j, Sheet I (Words (m j) I) T (W j)

def view (N : View I T W m) := ∑ j, visible (N j)

structure Measurements (w c ε p : ℝ) (n : ℕ) (K L : CMatrix I) (N : View I T W m) : Prop where
  weight : ∑ j, (hidden (N j)).trace.re = w
  count : ∑ j, m j * (hidden (N j)).trace.re ≤ 2 * n * p
  decoupled : ∑ j, traceNorm (decouple (hidden (N j))) ≤ c * Real.sqrt ε
  outside : (off V * view N).trace.re ≤ (code L).trace.re + c*ε
  parallel : (gap V K * view N).trace.re ≤ c*ε

def Polynomial (N : CMatrix I → CMatrix I → View I T W m) (q : J → ℕ) :=
  ∀ j (i : I) (a : T × W j), (fun K L z => N K L j (i,z) a) ∈ span I (m j) (q j)

omit [Fintype J] in
theorem extract (N : CMatrix I → CMatrix I → View I T W m) (h : Polynomial N q)
    (j : J) (b : T × W j) :
    ∃ H : Branch I (m j) (q j), ∀ K L i z,
      recordVector H K L (i,z) () = applyOut (Code.perp V) (N K L j) (i,z) b := by
  apply coefficients (fun i K L z => applyOut (Code.perp V) (N K L j) (i,z) b)
  intro i
  simp only [applyOut_entry]
  apply span_sum
  intro t
  exact Submodule.smul_mem _ ((Code.perp V) b.1 t) (h j i (t,b.2))

theorem lower [Nonempty I] (N : CMatrix I → CMatrix I → View I T W m)
    (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c)
    (hq : ∀ j, q j ≤ n) (h : Polynomial N q)
    (hh : ∀ p, 0 < p → p ≤ 1/8 → ∀ K L, Test p K L → Measurements V w c ε p n K L (N K L)) :
    rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) := by
  choose H hH using extract V N h
  let D : Family I := { J := J, B := fun j => T × W j, m := m, q := q, F := H }
  apply Score.lower D (fun j => (W j).basis) hk hw hw' hε he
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
