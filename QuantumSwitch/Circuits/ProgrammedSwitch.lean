import QuantumSwitch.Circuits.Programmed.Order
import QuantumSwitch.Circuits.Basic

/-!
# A programmed processor before or after one unconditional query

The preprocessing and postprocessing are fixed once the known processor
is chosen. The identity holds for an arbitrary mixed program and an
arbitrary channel B. Hence the later program preparation may depend on A,
while the two maps surrounding B are independent of both unknown boxes.
-/

namespace QuantumSwitch.ProgrammedSwitch

open QIT Matrix Wires

noncomputable section

variable {T H I : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
  (D : ReferenceIsometry (T × H) (T × I)) (B : Channel T T)

def processor : Channel ((Fin 2 × T) × H) (Fin 2 × T) :=
  (after D).outputChannel.comp ((B.prod (Channel.idChannel (I ⊕ H))).comp
    (Channel.ofReferenceIsometry (before D)))

theorem processor_kraus :
    (processor D B).map =
      MatrixMap.ofKraus (fun p : (T × T) × I => raw D (B.kraus p.1) p.2) := by
  have h₀ : ∀ X, (Channel.ofReferenceIsometry (before D)).map X =
      (before D).matrix * X * (before D).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (before D)
  have h := pre_isometry h₀ (prod_id_ofKraus (I ⊕ H) B B.map_eq_ofKraus)
  change (after D).outputChannel.map.comp
    ((B.prod (Channel.idChannel (I ⊕ H))).comp (Channel.ofReferenceIsometry (before D))).map = _
  rw [outputChannel_slices, h, MatrixMap.ofKraus_comp_ofKraus]
  rfl

theorem processor_exact (σ : State H) :
    Program.decode (processor D B) σ = qSwitch (Program.decode D.outputChannel σ) B := by
  obtain ⟨V,hV⟩ := factor σ
  apply channel_eq_of_map_eq
  rw [decode_kraus _ (processor_kraus D B) σ V hV,
    qSwitch_map_eq_ofKraus _ B (decode_kraus _ (outputChannel_slices D) σ V hV)
      B.map_eq_ofKraus]
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, order]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Resource-independent placement of a single unknown query. -/
theorem physical (read : Channel (T × H) T) :
    ∃ (R : Register) (pre : Channel ((Fin 2 × T) × H) (T × R))
      (post : Channel (T × R) (Fin 2 × T)),
      ∀ (σ : State H) (B : Channel T T),
        Program.decode (post.comp ((B.prod (Channel.idChannel R)).comp pre)) σ =
          qSwitch (Program.decode read σ) B := by
  refine ⟨Register.of (((T × H) × T) ⊕ H),
    Channel.ofReferenceIsometry (before read.krausStinespring),
    (after read.krausStinespring).outputChannel, fun σ B => ?_⟩
  simpa only [processor, Channel.krausStinespring_outputChannel] using
    processor_exact read.krausStinespring B σ

end

end QuantumSwitch.ProgrammedSwitch
