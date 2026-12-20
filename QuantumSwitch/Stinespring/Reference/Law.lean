import QuantumSwitch.Stinespring.Reference.Wires
import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Circuits.Single

/-!
# The common-draw comparison with all references inside the memory

The integral is the average output of two uses of the same isometry,
with the user's intervention between the calls. The only input registers
are the target T and the user's first memory R.
-/

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.JointReference

open Circuit

variable {T E R P : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  {A : Channel T T} (μ : DilationLaw A E) (M : Channel ((T × E) × R) (T × P))
  (Γ : Channel (T × R) ((T × E) × P))

def plainAverage (ρ : State (T × R)) : CMatrix ((T × E) × P) :=
  ∫ v, (commonUse v.iso M).map ρ.matrix ∂μ.measure

def error (ρ : State (T × R)) : ℝ :=
  (1/2 : ℝ) * traceNorm (Γ.map ρ.matrix - plainAverage μ M ρ)

def trivial (ρ : State (T × R)) : State ((T × R) × Unit) :=
  (Channel.reindex (Equiv.prodPUnit (T × R)).symm).applyState ρ

theorem discard_trivial (ρ : State (T × R)) :
    (Channel.reindex (Equiv.prodPUnit ((T × E) × P))).map
      (extend Unit Γ.map (trivial ρ).matrix) = Γ.map ρ.matrix :=
  DFunLike.congr_fun (remove_unit Γ.map) ρ.matrix

theorem plain_integrable (ρ : State (T × R)) :
    Integrable (fun v : Dilation A E => (commonUse v.iso M).map ρ.matrix) μ.measure := by
  have h := (Channel.reindex (Equiv.prodPUnit ((T × E) × P))).map.toContinuousLinearMap.integrable_comp
    (μ.idealOutput_integrable M (trivial ρ))
  exact h.congr (Filter.Eventually.of_forall fun v => discard_trivial (commonUse v.iso M) ρ)

theorem plain_average_trivial (ρ : State (T × R)) :
    plainAverage μ M ρ = (Channel.reindex (Equiv.prodPUnit ((T × E) × P))).map
      (μ.average M (trivial ρ)).matrix := by
  unfold plainAverage
  refine Eq.trans ?_ (DilationLaw.map_average μ M (trivial ρ)
    (Channel.reindex (Equiv.prodPUnit ((T × E) × P)))).symm
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    (discard_trivial (commonUse v.iso M) ρ).symm)

theorem error_trivial (ρ : State (T × R)) :
    error μ M Γ ρ = ((Γ.prod (Channel.idChannel Unit)).applyState (trivial ρ)).normalizedTraceDistance
      (μ.average M (trivial ρ)) := by
  rw [error,plain_average_trivial,← discard_trivial Γ ρ,← map_sub,reindex_norm]
  rfl

variable (S : Type) [Fintype S] [DecidableEq S]

theorem common_enlarge (V : ReferenceIsometry T (T × E)) :
    (commonUse V (enlarge S M)).map = augment S (commonUse V M).map := by
  let F := (Channel.ofReferenceIsometry V).map
  change (extend (P × S) F).comp ((enlarge S M).map.comp (extend (R × S) F)) =
    augment S ((extend P F).comp (M.map.comp (extend R F)))
  rw [augment_comp,augment_comp,augment_memory,augment_memory,enlarge_map]

def regroupState (ρ : State ((T × R) × S)) : State (T × R × S) :=
  (Channel.reindex (Equiv.prodAssoc T R S)).applyState ρ

theorem plain_average_enlarge (ρ : State ((T × R) × S)) :
    plainAverage μ (enlarge S M) (regroupState S ρ) =
      (Channel.reindex (Equiv.prodAssoc (T × E) P S)).map (μ.average M ρ).matrix := by
  unfold plainAverage
  refine Eq.trans ?_ (DilationLaw.map_average μ M ρ
    (Channel.reindex (Equiv.prodAssoc (T × E) P S))).symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [common_enlarge]
  exact augment_regroup S (commonUse v.iso M).map ρ.matrix

theorem error_enlarge (Γ' : Channel (T × R × S) ((T × E) × P × S))
    (h : Γ'.map = augment S Γ.map) (ρ : State ((T × R) × S)) :
    error μ (enlarge S M) Γ' (regroupState S ρ) =
      ((Γ.prod (Channel.idChannel S)).applyState ρ).normalizedTraceDistance (μ.average M ρ) := by
  have hs : Γ'.map (regroupState S ρ).matrix =
      (Channel.reindex (Equiv.prodAssoc (T × E) P S)).map (extend S Γ.map ρ.matrix) := by
    rw [h]
    exact augment_regroup S Γ.map ρ.matrix
  rw [error,hs,plain_average_enlarge,← map_sub,reindex_norm]
  rfl

end QuantumSwitch.JointReference
