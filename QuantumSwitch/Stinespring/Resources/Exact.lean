import QuantumSwitch.Stinespring.Resources.Coefficients
import QuantumSwitch.Stinespring.Resources.Banks
import QuantumSwitch.Stinespring.Programming.Ensemble
import QuantumSwitch.Stinespring.Yoshida.Physical
import QuantumSwitch.Circuits.Basic

/-!
# Exact preparation from ordinary parallel channel queries

We give known preprocessing and postprocessing around 2L ordinary calls.
The output equals the integral of two L-site program banks with a common
hidden dilation and a common continuous phase. The factorization is
checked before any retrieval, for every channel on the input register.

Source: arXiv:2611.10615v5, supplementary construction for Theorem S3.2.
-/

namespace QuantumSwitch

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Resource

open DME

variable {T E : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype E] [DecidableEq E]
  {A : Channel T T} (V₀ : ReferenceIsometry T (T × E))

def input (L : ℕ) : Channel Unit (Words (2 * L) T × Memory (2 * L) (T × E)) :=
  prepare V₀ (State.maximallyMixed T) (2 * L)

def output (T E : Type) [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (L : ℕ) : Channel (Words (2 * L) (T × E) × Memory (2 * L) (T × E))
      (Bank T E L × Bank T E L) :=
  (Channel.reindex (banks (T × E) L)).comp (finish (T × E) (2 * L))

set_option maxHeartbeats 800000 in
theorem fixed_dilation (v : Dilation A E) (L : ℕ) :
    (output T E L).map
      (((Yoshida.product v.iso (2 * L)).prod (Channel.idChannel (Memory (2 * L) (T × E)))).map
        ((input V₀ L).map 1)) =
      ∫ θ, Program.pairMatrix (samples V₀ L) v θ ∂angleLaw := by
  rw [output, Wires.comp_map, reindex_map]
  ext i j
  obtain ⟨⟨x,u⟩,rfl⟩ := (banks (T × E) L).surjective i
  obtain ⟨⟨y,w⟩,rfl⟩ := (banks (T × E) L).surjective j
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Yoshida.entry_integral (pair_integrable_phase V₀ angleLaw L v)]
  change (finish (T × E) (2 * L)).map
    (((Channel.ofReferenceIsometry (power v.iso (2 * L))).prod
      (Channel.idChannel (Memory (2 * L) (T × E)))).map
      ((prepare V₀ (State.maximallyMixed T) (2 * L)).map 1)) (x,u) (y,w) =
    ∫ θ, (((sample V₀ v.iso θ).tensorPower L).prod ((sample V₀ v.iso θ).tensorPower L)).matrix
      (banks (T × E) L (x,u)) (banks (T × E) L (y,w)) ∂angleLaw
  simp_rw [prepared_entry, banks_entry, average_entry]

variable [Nonempty E]

set_option maxHeartbeats 800000 in
theorem prepared (v : Dilation A E) (L : ℕ) :
    ((output T E L).comp
      (((Yoshida.batch E A (2 * L)).prod (Channel.idChannel (Memory (2 * L) (T × E)))).comp
        (input V₀ L))).map 1 =
      programMatrix V₀ (DilationLaw.haar v) angleLaw L := by
  rw [Wires.comp_map, Wires.comp_map, Yoshida.batch_map_ref v]
  have h := (output T E L).map.toContinuousLinearMap.integral_comp_comm
    (Yoshida.product_ref_integrable v (2 * L) ((input V₀ L).map 1))
  refine h.symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => fixed_dilation V₀ u L)

end Resource

namespace DME

/-- A fixed known input embedding in the same environment as the canonical dilation. -/
def known (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    ReferenceIsometry T (T × (T × T)) :=
  ReferenceIsometry.ofInjective (fun t => (t,Classical.choice (inferInstance : Nonempty (T × T))))
    (fun _ _ h => congrArg Prod.fst h)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
/-- The complete preparation uses ordinary tensor-power calls, with
preprocessing and postprocessing chosen independently of A. -/
theorem program_exact {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (L : ℕ) :
    ∃ (R₀ : Register)
      (U : Channel Unit (TensorPower T (2 * L) × R₀))
      (V : Channel (TensorPower T (2 * L) × R₀)
        (Bank T (T × T) L × Bank T (T × T) L)),
    ∀ A : Channel T T,
      (V.comp (((A.tensorPower (2 * L)).prod (Channel.idChannel R₀)).comp U)).map 1 =
        programMatrix (known T) (DilationLaw.canonicalHaar A) angleLaw L := by
  refine ⟨Register.of (Yoshida.Perm (2 * L) × Resource.Memory (2 * L) (T × (T × T))),
    Yoshida.withPre (Resource.input (known T) L),
    Yoshida.withPost (Resource.output T (T × T) L), fun A => ?_⟩
  rw [Yoshida.physical]
  exact Resource.prepared (known T) (Dilation.canonical A) L

end DME

end

end QuantumSwitch
