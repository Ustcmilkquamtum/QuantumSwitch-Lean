import QuantumSwitch.Stinespring.Yoshida.Processing
import QuantumSwitch.Channels.CompleteBound
import QuantumSwitch.Channels.TraceAverage

/-!
# Taking the common-dilation mean inside a larger circuit

Every operation around the common random channel is independent of the
sample. In particular the auxiliary reference stays arbitrary.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E X Y Z : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Nonempty E] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {A : Channel T T}

structure Mean (v : Dilation A E) (M : Channel X Y) (F : Dilation A E → Channel X Y) : Prop where
  continuous (B : CMatrix X) : Continuous (fun u => (F u).map B)
  integral (B : CMatrix X) :
    M.map B = ∫ u, (F u).map B ∂(DilationLaw.haar v).measure

namespace Mean

variable {v : Dilation A E} {M : Channel X Y} {F : Dilation A E → Channel X Y}
    (h : Mean v M F)

include h

theorem integrable (B : CMatrix X) :
    Integrable (fun u => (F u).map B) (DilationLaw.haar v).measure := by
  have hc := h.continuous B
  exact (integrable_map_measure hc.aestronglyMeasurable
    v.rotate_continuous.measurable.aemeasurable).mpr
      ((hc.comp v.rotate_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

theorem pre (G : Channel Z X) : Mean v (M.comp G) (fun u => (F u).comp G) :=
  ⟨fun B => h.continuous (G.map B), fun B => h.integral (G.map B)⟩

theorem post (G : Channel Y Z) : Mean v (G.comp M) (fun u => G.comp (F u)) := by
  refine ⟨fun B => (LinearMap.continuous_of_finiteDimensional G.map).comp (h.continuous B), ?_⟩
  intro B
  rw [Wires.comp_map, h.integral]
  exact (G.map.toContinuousLinearMap.integral_comp_comm (h.integrable B)).symm

theorem extend (S : Type) [Fintype S] [DecidableEq S] :
    Mean v (M.prod (Channel.idChannel S)) (fun u => (F u).prod (Channel.idChannel S)) := by
  have hc (B : CMatrix (X × S)) : Continuous (fun u =>
      ((F u).prod (Channel.idChannel S)).map B) := by
    apply continuous_matrix
    rintro ⟨x,i⟩ ⟨y,j⟩
    simp_rw [prod_id_entry]
    exact (h.continuous (block B i j)).matrix_elem x y
  refine ⟨hc, fun B => ?_⟩
  have hi : Integrable (fun u => ((F u).prod (Channel.idChannel S)).map B)
      (DilationLaw.haar v).measure := (integrable_map_measure (hc B).aestronglyMeasurable
    v.rotate_continuous.measurable.aemeasurable).mpr
      (((hc B).comp v.rotate_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Yoshida.entry_integral hi]
  simp only [prod_id_entry]
  rw [h.integral, Yoshida.entry_integral (h.integrable _)]

theorem bound {D : Channel X Y} {ε : ℝ} (hb : ∀ u, CompleteBound (F u) D ε) :
    CompleteBound M D ε := by
  intro S _ _ ρ
  have he := h.extend S
  refine state_distance_of_mean_le
    (f := fun u => ((F u).prod (Channel.idChannel S)).applyState ρ)
    (g := fun _ => (D.prod (Channel.idChannel S)).applyState ρ)
    (he.integrable ρ.matrix) (integrable_const _) (he.integral ρ.matrix)
    (by simp) (Filter.Eventually.of_forall fun u => hb u S ρ)

end Mean

end

end QuantumSwitch.Accuracy.TwoSided.Routing
