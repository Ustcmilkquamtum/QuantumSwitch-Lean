import Accuracy.Lower.Frame.MatrixBounds
import QuantumSwitch.Channels.Entry

/-!
# Testing a purified channel with a reference

For a contraction on the visible output and the reference, the
expectation is a sum of matrix elements on the individual Kraus
vectors. We keep the factor one for effects and two for arbitrary
contractions in the complete-distance guarantee.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker MatrixOrder ComplexOrder

variable {X Y R E F : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype R] [DecidableEq R] [Fintype E] [Fintype F]

theorem Bound.le_one {M : Matrix Y X ℂ} (h : Bound 1 M) : Mᴴ * M ≤ 1 := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian,
    fun x => ?_⟩
  change 0 ≤ overlap x ((1 - Mᴴ * M) *ᵥ x)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, overlap_sub_right,
    adjoint_pair Mᴴ, Matrix.conjTranspose_conjTranspose, overlap_self, overlap_self]
  have he := h x
  rw [one_mul] at he
  simpa [Complex.nonneg_iff] using he

def pureInput (u : X → ℂ) (h : weight u = 1) : QIT.State X :=
  (PureVector.mk u (by rw [show rankOneMatrix u = Matrix.vecMulVec u (star u) from rfl,
    weight_outer, h, Complex.ofReal_one])).state

def runVec (K : E → CMatrix X) (u : X × R → ℂ) (e : E) : X × R → ℂ :=
  (K e ⊗ₖ (1 : CMatrix R)) *ᵥ u

def test (K : E → CMatrix X) (u v : X × R → ℂ) (M : CMatrix (X × R)) : ℂ :=
  ∑ e, overlap (runVec K u e) (M *ᵥ runVec K v e)

theorem test_trace (K : E → CMatrix X) (u v : X × R → ℂ) (M : CMatrix (X × R)) :
    test K u v M =
      (MatrixMap.kron (MatrixMap.ofKraus K) (Channel.idChannel R).map
        (Matrix.vecMulVec v (star u)) * M).trace := by
  rw [Comb.kraus_memory (T := .of X) (.of R), ← cross_self, cross_apply,
    Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

variable {K : E → CMatrix X} {G : F → CMatrix X} {ε : ℝ} {Φ Ψ : Channel X X}
    {u v : X × R → ℂ} {M : CMatrix (X × R)}

theorem test_pure (hK : Φ.map = MatrixMap.ofKraus K) (hu : weight u = 1)
    (M : CMatrix (X × R)) :
    test K u u M =
      (((Φ.prod (Channel.idChannel R)).applyState (pureInput u hu)).matrix * M).trace := by
  rw [test_trace, ← hK]
  rfl

theorem test_distance (h : CompleteBound Φ Ψ ε) (hK : Φ.map = MatrixMap.ofKraus K)
    (hG : Ψ.map = MatrixMap.ofKraus G) (hu : weight u = 1) (hM : Bound 1 M) :
    ‖test K u u M - test G u u M‖ ≤ 2 * ε := by
  let ρ := (Φ.prod (Channel.idChannel R)).applyState (pureInput u hu)
  let σ := (Ψ.prod (Channel.idChannel R)).applyState (pureInput u hu)
  have hh : (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ ε := h R (pureInput u hu)
  rw [test_pure hK hu, test_pure hG hu, ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact (traceNorm_variational_contraction_abs_trace_le (ρ.matrix - σ.matrix) _ hM.le_one).trans
    (by linarith only [hh])

theorem test_effect (h : CompleteBound Φ Ψ ε) (hK : Φ.map = MatrixMap.ofKraus K)
    (hG : Ψ.map = MatrixMap.ofKraus G) (hu : weight u = 1)
    {L : Matrix Y (X × R) ℂ} (hL : Bound 1 L) :
    (test K u u (Lᴴ * L)).re - (test G u u (Lᴴ * L)).re ≤ ε := by
  let ρ := (Φ.prod (Channel.idChannel R)).applyState (pureInput u hu)
  let σ := (Ψ.prod (Channel.idChannel R)).applyState (pureInput u hu)
  have hh : ρ.normalizedTraceDistance σ ≤ ε := h R (pureInput u hu)
  rw [QIT.State.normalizedTraceDistance_eq_posPart_trace] at hh
  rw [test_pure hK hu, test_pure hG hu, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact (hermitian_trace_mul_effect_le_posPart_trace (ρ.matrix - σ.matrix) _
    (ρ.pos.isHermitian.sub σ.pos.isHermitian)
    (Matrix.posSemidef_conjTranspose_mul_self L) hL.le_one).trans hh

omit [DecidableEq X] in
theorem test_compress (K : E → CMatrix X) (u v : X × R → ℂ)
    (L N : Matrix Y (X × R) ℂ) (M : CMatrix Y) :
    test K u v (Lᴴ * M * N) =
      ∑ e, overlap (L *ᵥ runVec K u e) (M *ᵥ (N *ᵥ runVec K v e)) := by
  simp only [test, ← Matrix.mulVec_mulVec, adjoint_pair Lᴴ, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq X] in
theorem test_weight (K : E → CMatrix X) (u : X × R → ℂ) (L : Matrix Y (X × R) ℂ) :
    test K u u (Lᴴ * L) = ((∑ e, weight (L *ᵥ runVec K u e) : ℝ) : ℂ) := by
  simp only [test, ← Matrix.mulVec_mulVec, adjoint_pair Lᴴ, Matrix.conjTranspose_conjTranspose,
    overlap_self, Complex.ofReal_sum]

end QuantumSwitch.Accuracy.Lower.Frame
