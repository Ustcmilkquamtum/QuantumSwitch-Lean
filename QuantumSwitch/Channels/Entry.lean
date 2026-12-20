import QuantumSwitch.Channels.Testing
import QIT.States.MaximallyEntangled
import QIT.States.TraceNorm.Variational

/-!
# Entrywise tests of the complete simulation guarantee

A single maximally entangled input suffices for all the fixed-dimensional
tests in the mixed-response bound. The factor card X is kept explicit.
-/

noncomputable section
namespace QuantumSwitch
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem norm_entry_le_traceNorm (M : CMatrix X) (i j : X) :
    ‖M i j‖ ≤ traceNorm M := by
  have he : Matrix.single i i (1 : ℂ) ≤ 1 := by
    change (POVM.coordinate X).effects i ≤ 1
    rw [← (POVM.coordinate X).sum_eq_one]
    exact Finset.single_le_sum (fun k _ => nonneg_iff_posSemidef.mpr
      ((POVM.coordinate X).pos k)) (Finset.mem_univ i)
  have hs : (Matrix.single j i (1 : ℂ))ᴴ * Matrix.single j i 1 ≤ 1 := by
    simpa [Matrix.conjTranspose_single] using he
  simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Complex.abs] using
    traceNorm_variational_contraction_abs_trace_le M _ hs

theorem state_entry {ρ σ : State X} {ε : ℝ}
    (h : ρ.normalizedTraceDistance σ ≤ ε) (i j : X) :
    ‖ρ.matrix i j - σ.matrix i j‖ ≤ 2 * ε := by
  change (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ ε at h
  exact (norm_entry_le_traceNorm (ρ.matrix - σ.matrix) i j).trans (by linarith)

theorem entangled_cut [Nonempty X] (i j : X) :
    Circuit.cut (State.maximallyEntangled (Equiv.refl X)).matrix i j =
      (Fintype.card X : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := by
  have hs : (Real.sqrt (Fintype.card X : ℝ) : ℂ)⁻¹ *
        (Real.sqrt (Fintype.card X : ℝ) : ℂ)⁻¹ = (Fintype.card X : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  ext x y
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      simp [Circuit.cut, State.maximallyEntangled_matrix, PureVector.maximallyEntangled_amp, hs]
    · simp [Circuit.cut, State.maximallyEntangled_matrix, PureVector.maximallyEntangled_amp,
        hy, Ne.symm hy]
  · simp [Circuit.cut, State.maximallyEntangled_matrix, PureVector.maximallyEntangled_amp,
      hx, Ne.symm hx]

/-- Matrix element on a matrix unit, including coherences between two
orthogonal inputs. -/
theorem complete_entry [Nonempty X] {Φ Ψ : Channel X Y} {ε : ℝ} (h : CompleteBound Φ Ψ ε)
    (i j : X) (u v : Y) :
    ‖Φ.map (Matrix.single i j 1) u v - Ψ.map (Matrix.single i j 1) u v‖ ≤
      Fintype.card X * (2 * ε) := by
  let ρ := State.maximallyEntangled (Equiv.refl X)
  have e := state_entry (h X ρ) (u,i) (v,j)
  change ‖Circuit.extend X Φ.map ρ.matrix (u,i) (v,j) -
      Circuit.extend X Ψ.map ρ.matrix (u,i) (v,j)‖ ≤ _ at e
  simp only [Circuit.extend_apply, ρ, entangled_cut, map_smul, Matrix.smul_apply,
    smul_eq_mul, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast] at e
  exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card X)).mp e

/-- A vanishing complete error identifies the entire channel. -/
theorem CompleteBound.eq_of_zero [Nonempty X] {Φ Ψ : Channel X Y}
    (h : CompleteBound Φ Ψ 0) : Φ = Ψ := by
  have hm : Φ.map = Ψ.map := by
    apply MatrixMap.choi_inj
    ext ⟨i, u⟩ ⟨j, v⟩
    have h0 := complete_entry h i j u v
    simp only [mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  cases Φ
  cases Ψ
  cases hm
  rfl

end QuantumSwitch
