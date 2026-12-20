import QuantumSwitch.Channels.Hybrid
import QuantumSwitch.Circuits.Memory
import QIT.Classical.Bridge

/-! # Basis tests implied by the complete error criterion -/

open QIT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch

variable {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

theorem diagonal_le_distance (ρ σ : State U) (i : U) :
    (ρ.matrix i i).re - (σ.matrix i i).re ≤ ρ.normalizedTraceDistance σ := by
  have h : (Matrix.single i i (1 : ℂ)) ≤ 1 := by
    change (POVM.coordinate U).effects i ≤ 1
    rw [← (POVM.coordinate U).sum_eq_one]
    exact Finset.single_le_sum (fun j _ => (Matrix.nonneg_iff_posSemidef.mpr
      ((POVM.coordinate U).pos j))) (Finset.mem_univ i)
  rw [State.normalizedTraceDistance_eq_posPart_trace]
  simpa only [Matrix.trace_mul_single, Matrix.sub_apply, MulOpposite.op_one, one_smul, Complex.sub_re] using
    hermitian_trace_mul_effect_le_posPart_trace (ρ.matrix - σ.matrix) _
      (ρ.pos.isHermitian.sub σ.pos.isHermitian) (posSemidef_single i) h

theorem CompleteBound.basis {Φ Ψ : Channel T U} {ε : ℝ} (h : CompleteBound Φ Ψ ε)
    (i : T) (j : U) :
    (Φ.map (Matrix.single i i 1) j j).re - (Ψ.map (Matrix.single i i 1) j j).re ≤ ε := by
  let ρ := QIT.Classical.basisState (i,())
  have hρ : Circuit.cut ρ.matrix () () = Matrix.single i i 1 := by
    ext x y
    simp [ρ, Circuit.cut, Matrix.single_apply]
  have h' := (diagonal_le_distance _ _ (j,())).trans (h Unit ρ)
  change (Circuit.extend Unit Φ.map ρ.matrix (j,()) (j,())).re -
    (Circuit.extend Unit Ψ.map ρ.matrix (j,()) (j,())).re ≤ ε at h'
  simpa only [Circuit.extend_apply, hρ] using h'

/-- A deterministic bit test which accepts one ideal experiment and rejects
the other is impossible to approximate by one common channel below 1/2. -/
theorem distinguish_inputs {Φ Ψ Γ : Channel T U} {ε : ℝ} (hε : ε < 1/2)
    (i : T) (j : U) (hΦ : Φ.map (Matrix.single i i 1) j j = 1)
    (hΨ : Ψ.map (Matrix.single i i 1) j j = 0)
    (h1 : CompleteBound Γ Φ ε) (h2 : CompleteBound Γ Ψ ε) : False := by
  have h := (h1.symm.trans h2).basis i j
  rw [hΦ, hΨ, Complex.one_re, Complex.zero_re] at h
  linarith

end QuantumSwitch
