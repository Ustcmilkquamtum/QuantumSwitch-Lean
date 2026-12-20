import QuantumSwitch.Stinespring.Yoshida.Physical

/-!
# Processing the implementation of a common random dilation

The tester can be absorbed into fixed pre- and postprocessing, carrying
arbitrary private memory across the unknown block. An additional external
reference is never acted on. This form permits direct nonlinear distance
estimates by averaging the output states.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E X Y R S : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Nonempty E] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] {n : ℕ} {A : Channel T T}

def process (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (D : Channel (Words n T) (Words n (T × E))) : Channel X Y :=
  G.comp ((D.prod (Channel.idChannel R)).comp F)

omit [Nonempty E] in
theorem process_continuous (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (B : CMatrix X) :
    Continuous (fun v : Dilation A E => (process F G (product v.iso n)).map B) :=
  (LinearMap.continuous_of_finiteDimensional G.map).comp
    (product_ref_continuous n (F.map B))

theorem process_integrable (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (v : Dilation A E) (B : CMatrix X) :
    Integrable (fun u : Dilation A E => (process F G (product u.iso n)).map B)
      (DilationLaw.haar v).measure :=
  G.map.toContinuousLinearMap.integrable_comp (product_ref_integrable v n (F.map B))

theorem process_mean (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (v : Dilation A E) (B : CMatrix X) :
    (process F G (batch E A n)).map B =
      ∫ u : Dilation A E, (process F G (product u.iso n)).map B ∂(DilationLaw.haar v).measure := by
  rw [process, Wires.comp_map, Wires.comp_map, batch_map_ref v]
  exact (G.map.toContinuousLinearMap.integral_comp_comm
    (product_ref_integrable v n (F.map B))).symm

theorem process_ref_integrable (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (v : Dilation A E) (ρ : State (X × S)) :
    Integrable (fun u : Dilation A E =>
      (((process F G (product u.iso n)).prod (Channel.idChannel S)).applyState ρ).matrix)
      (DilationLaw.haar v).measure := by
  have h : Continuous (fun u : Dilation A E =>
      ((process F G (product u.iso n)).prod (Channel.idChannel S)).map ρ.matrix) := by
    apply continuous_matrix
    rintro ⟨x,i⟩ ⟨y,j⟩
    simp_rw [prod_id_entry]
    exact (process_continuous F G (block ρ.matrix i j)).matrix_elem x y
  exact (integrable_map_measure h.aestronglyMeasurable
    v.rotate_continuous.measurable.aemeasurable).mpr
      ((h.comp v.rotate_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

theorem process_ref_mean (F : Channel X (Words n T × R)) (G : Channel (Words n (T × E) × R) Y)
    (v : Dilation A E) (ρ : State (X × S)) :
    (((process F G (batch E A n)).prod (Channel.idChannel S)).applyState ρ).matrix =
      ∫ u : Dilation A E,
        (((process F G (product u.iso n)).prod (Channel.idChannel S)).applyState ρ).matrix
        ∂(DilationLaw.haar v).measure := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [entry_integral (process_ref_integrable F G v ρ)]
  simp only [Channel.applyState, prod_id_entry]
  rw [process_mean F G v, entry_integral (process_integrable F G v _)]

end

end QuantumSwitch.Yoshida
