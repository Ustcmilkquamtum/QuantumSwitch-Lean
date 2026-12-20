import QuantumSwitch.Channels.Induced.Tags

/-!
# The half-diamond norm as a completely induced trace-norm supremum

The input ball here contains every complex matrix of trace norm at most
one. The reference ranges over all finite dimensions.
-/

open QIT Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Induced

open Circuit

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] {ε : ℝ}

theorem state_norm (ρ : State X) : traceNorm ρ.matrix = 1 := by
  rw [traceNorm_posSemidef_eq_trace_re _ ρ.pos,ρ.trace_re_eq_one]

def actions (L : MatrixMap X Y) : Set ℝ :=
  {z | ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (M : CMatrix (X × R)),
    traceNorm M ≤ 1 ∧ traceNorm (extend R L M) = z}

theorem actions_zero (L : MatrixMap X Y) : 0 ∈ actions L := by
  exact ⟨Unit,inferInstance,inferInstance,0,by simp,by simp⟩

theorem actions_bounded (Φ Ψ : Channel X Y) : BddAbove (actions (Φ.map - Ψ.map)) := by
  have h : CompleteBound Φ Ψ 1 := fun _ _ _ _ => state_distance_le_one _ _
  refine ⟨2,?_⟩
  rintro _ ⟨R,hR,dR,M,hM,rfl⟩
  exact (on_matrix h M).trans (by linarith)

theorem actions_le [Nonempty X] {Φ Ψ : Channel X Y} (h : CompleteBound Φ Ψ ε) :
    sSup (actions (Φ.map - Ψ.map)) ≤ 2 * ε := by
  have hn : 0 ≤ ε := by
    let ρ : State (X × Unit) := QIT.Classical.basisState (Classical.arbitrary (X × Unit))
    have he := amplified_states h ρ
    linarith only [he,traceNorm_nonneg (extend Unit (Φ.map - Ψ.map) ρ.matrix)]
  apply csSup_le ⟨0,actions_zero _⟩
  rintro _ ⟨R,hR,dR,M,hM,rfl⟩
  exact (on_matrix h M).trans (mul_le_of_le_one_right (by positivity) hM)

theorem state_le_actions (Φ Ψ : Channel X Y) (ρ : State (X × R)) :
    traceNorm (extend R (Φ.map - Ψ.map) ρ.matrix) ≤ sSup (actions (Φ.map - Ψ.map)) :=
  le_csSup (actions_bounded Φ Ψ) ⟨R,inferInstance,inferInstance,ρ.matrix,(state_norm ρ).le,rfl⟩

end QuantumSwitch.Induced

namespace QuantumSwitch
open Induced Circuit

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Φ Ψ : Channel X Y} {ε : ℝ}

/-- A homogeneous formulation on all matrices. No positivity, trace
normalization, or Hermiticity assumption is imposed on the input. -/
theorem CompleteBound.iff_all_matrices :
    CompleteBound Φ Ψ ε ↔
      ∀ (R : Type) [Fintype R] [DecidableEq R] (M : CMatrix (X × R)),
        traceNorm (MatrixMap.kron (Φ.map - Ψ.map) (Channel.idChannel R).map M) ≤
          2 * ε * traceNorm M := by
  constructor
  · exact fun h _ _ _ M => on_matrix h M
  · intro h R _ _ ρ
    rw [Channel.ancillaChannelTraceDistance_eq_channelDifferenceAction]
    change (1/2:ℝ) * traceNorm (extend R (Φ.map - Ψ.map) ρ.matrix) ≤ ε
    have he : traceNorm (extend R (Φ.map - Ψ.map) ρ.matrix) ≤ 2*ε*traceNorm ρ.matrix :=
      h R ρ.matrix
    rw [state_norm] at he
    linarith

variable [Nonempty X]

/-- Agreement of the state-based quantity with the full trace-norm
supremum over all finite auxiliary spaces and general input operators. -/
theorem diamondDistance_eq_half_induced (Φ Ψ : Channel X Y) :
    Channel.diamondTraceDistance Φ Ψ = (1/2:ℝ) * sSup (actions (Φ.map - Ψ.map)) := by
  apply le_antisymm
  · apply CompleteBound.iff_diamond.mp
    intro R _ _ ρ
    rw [Channel.ancillaChannelTraceDistance_eq_channelDifferenceAction]
    exact mul_le_mul_of_nonneg_left (state_le_actions Φ Ψ ρ) (by norm_num)
  · have h : CompleteBound Φ Ψ (Channel.diamondTraceDistance Φ Ψ) :=
      CompleteBound.iff_diamond.mpr le_rfl
    linarith only [actions_le h]

theorem CompleteBound.iff_half_induced :
    CompleteBound Φ Ψ ε ↔ (1/2:ℝ) * sSup (actions (Φ.map - Ψ.map)) ≤ ε := by
  rw [CompleteBound.iff_diamond,diamondDistance_eq_half_induced]

end QuantumSwitch
