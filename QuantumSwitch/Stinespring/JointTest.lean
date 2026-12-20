import QuantumSwitch.Channels.Wires
import QIT.States.TraceNorm.Spectral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support

/-!
# The joint test of two uses of one hidden dilation

The distribution is a Borel probability measure on the space of actual
dilations of the specified input channel. It can depend on this channel,
but it is fixed before the tester's input, memories and intervening operation.
A single draw fixes both calls. Averaging is **inside** the trace distance.

Source: arXiv:2611.10615v5 S4 and Accuracy Note, Eq. (3).
-/

namespace QuantumSwitch

open QIT Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {T E R P S : Type}
  [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype S] [DecidableEq S]

/-- The output space E is fixed, including any allowed padding. -/
structure Dilation (A : Channel T T) (E : Type) [Fintype E] [DecidableEq E] where
  iso : ReferenceIsometry T (T × E)
  realizes : iso.outputChannel = A

namespace Dilation

variable {A : Channel T T}

theorem matrix_ext {v w : Dilation A E} (h : v.iso.matrix = w.iso.matrix) : v = w := by
  rcases v with ⟨⟨V,_⟩,_⟩
  rcases w with ⟨⟨W,_⟩,_⟩
  change V = W at h
  subst W
  rfl

instance : TopologicalSpace (Dilation A E) :=
  TopologicalSpace.induced (fun v => v.iso.matrix) inferInstance

theorem embedding_matrix :
    Topology.IsEmbedding (fun v : Dilation A E => v.iso.matrix) :=
  ⟨⟨rfl⟩, fun _ _ h => matrix_ext h⟩

instance : T2Space (Dilation A E) := embedding_matrix.t2Space
instance : SecondCountableTopology (Dilation A E) :=
  embedding_matrix.secondCountableTopology

instance : MeasurableSpace (Dilation A E) := borel _
instance : BorelSpace (Dilation A E) := ⟨rfl⟩

@[fun_prop] theorem continuous_matrix :
    Continuous (fun v : Dilation A E => v.iso.matrix) :=
  continuous_induced_dom

/-- Existence in the canonical environment of dimension d². -/
def canonical (A : Channel T T) : Dilation A (T × T) where
  iso := A.krausStinespring
  realizes := A.krausStinespring_outputChannel

end Dilation

/-- A hidden law on physical Stinespring isometries of A. -/
structure DilationLaw (A : Channel T T) (E : Type) [Fintype E] [DecidableEq E] where
  measure : Measure (Dilation A E)
  probability : IsProbabilityMeasure measure

attribute [instance] DilationLaw.probability

namespace DilationLaw

variable {A : Channel T T}

/-- A law on an empty set of possible dilations is excluded. -/
theorem nonempty (μ : DilationLaw A E) : Nonempty (Dilation A E) :=
  nonempty_of_isProbabilityMeasure μ.measure

/-- In particular, the topological support contains an actual dilation. -/
theorem nonempty_support (μ : DilationLaw A E) : μ.measure.support.Nonempty :=
  Measure.nonempty_support (NeZero.ne μ.measure)

/-- A fixed isometry is the special case of a point mass. -/
def fixed (v : Dilation A E) : DilationLaw A E where
  measure := Measure.dirac v
  probability := inferInstance

end DilationLaw

/-- One operational intervention between two successive uses of the same V.
R is the tester's initial memory and P its memory after the intervention. -/
def commonUse (V : ReferenceIsometry T (T × E)) (M : Channel ((T × E) × R) (T × P)) :
    Channel (T × R) ((T × E) × P) :=
  ((Channel.ofReferenceIsometry V).prod (Channel.idChannel P)).comp
    (M.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel R)))

variable {A : Channel T T}

namespace DilationLaw

/-- Dependence of the dilation-amplitude map on the single draw. -/
private theorem keep_continuous (R : Type) [Fintype R] [DecidableEq R] :
    Continuous (fun v : Dilation A E => Wires.keep R v.iso.matrix) := by
  apply continuous_matrix
  rintro ⟨x,r⟩ ⟨t,s⟩
  simp only [Wires.keep_apply]
  by_cases h : r = s
  · simp only [h, ite_true]
    exact Dilation.continuous_matrix.matrix_elem x t
  · simp only [ite_eq_right h]
    exact continuous_const

/-- For any input matrix and any physically allowed intervention the joint
output varies continuously with the common isometry. -/
theorem commonUse_continuous (M : Channel ((T × E) × R) (T × P)) (X : CMatrix (T × R)) :
    Continuous (fun v : Dilation A E => (commonUse v.iso M).map X) := by
  have hR := keep_continuous (A := A) (E := E) R
  have hP := keep_continuous (A := A) (E := E) P
  change Continuous (fun v : Dilation A E =>
    ((Channel.ofReferenceIsometry v.iso).prod (Channel.idChannel P)).map
      (M.map (((Channel.ofReferenceIsometry v.iso).prod (Channel.idChannel R)).map X)))
  simp_rw [Wires.prod_id_isometry]
  have h₁ := (hR.matrix_mul (continuous_const (y := X))).matrix_mul hR.matrix_conjTranspose
  have h₂ := (LinearMap.continuous_of_finiteDimensional M.map).comp h₁
  exact (hP.matrix_mul h₂).matrix_mul hP.matrix_conjTranspose

/-- The auxiliary reference S is arbitrary and may be entangled with TR. -/
def idealOutput (M : Channel ((T × E) × R) (T × P)) (ρ : State ((T × R) × S))
    (v : Dilation A E) : State (((T × E) × P) × S) :=
  ((commonUse v.iso M).prod (Channel.idChannel S)).applyState ρ

theorem idealOutput_continuous (M : Channel ((T × E) × R) (T × P))
    (ρ : State ((T × R) × S)) :
    Continuous (fun v : Dilation A E => (idealOutput M ρ v).matrix) := by
  apply continuous_matrix
  intro x y
  change Continuous (fun v : Dilation A E =>
    MatrixMap.kron (commonUse v.iso M).map (Channel.idChannel S).map ρ.matrix x y)
  simp_rw [MatrixMap.kron_idChannel_apply_slice]
  exact (commonUse_continuous (A := A) M
    (ρ.matrix.submatrix (fun t => (t,x.2)) (fun t => (t,y.2)))).matrix_elem x.1 y.1

variable (μ : DilationLaw A E)

/-- The average is a genuine Bochner integral. The integrand is bounded by
the state trace, uniformly in the isometry and the intervention. -/
theorem idealOutput_integrable (M : Channel ((T × E) × R) (T × P))
    (ρ : State ((T × R) × S)) :
    Integrable (fun v : Dilation A E => (idealOutput M ρ v).matrix) μ.measure := by
  refine (integrable_const (μ := μ.measure) ‖(1 : CMatrix (((T × E) × P) × S))‖).mono'
    (idealOutput_continuous M ρ).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro v
  have h := State.norm_le_trace_re_mul_norm_one_of_posSemidef (idealOutput M ρ v).pos
  simpa only [(idealOutput M ρ v).trace_eq_one, Complex.one_re, one_mul] using h

private theorem mean_state {Ω U : Type} [MeasurableSpace Ω] [Fintype U] [DecidableEq U]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (f : Ω → State U)
    (h : Integrable (fun z => (f z).matrix) ν) :
    (∫ z, (f z).matrix ∂ν).PosSemidef ∧ (∫ z, (f z).matrix ∂ν).trace = 1 := by
  let K : Set (CMatrix U) := {X | X.PosSemidef ∧ X.trace = 1}
  have closed : IsClosed K :=
    Matrix.posSemidef_is_closed.inter (isClosed_eq (Continuous.matrix_trace continuous_id)
      continuous_const)
  have convex : Convex ℝ K := by
    rintro X ⟨hX,tx⟩ Y ⟨hY,ty⟩ a b ha hb hab
    constructor
    · exact (hX.smul ha).add (hY.smul hb)
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tx, ty, ← add_smul, hab,
        one_smul]
  exact convex.integral_mem closed
    (Filter.Eventually.of_forall fun z => ⟨(f z).pos, (f z).trace_eq_one⟩) h

/-- Average the physical joint output before taking any distance. -/
def average (M : Channel ((T × E) × R) (T × P)) (ρ : State ((T × R) × S)) :
    State (((T × E) × P) × S) where
  matrix := ∫ v, (idealOutput M ρ v).matrix ∂μ.measure
  pos := (mean_state (idealOutput M ρ) (μ.idealOutput_integrable M ρ)).1
  trace_eq_one := (mean_state (idealOutput M ρ) (μ.idealOutput_integrable M ρ)).2

theorem average_matrix (M : Channel ((T × E) × R) (T × P)) (ρ : State ((T × R) × S)) :
    (μ.average M ρ).matrix = ∫ v, (idealOutput M ρ v).matrix ∂μ.measure := rfl

/-- Any fixed postprocessing can be moved inside the integral. -/
theorem map_average {U : Type} [Fintype U] [DecidableEq U]
    (M : Channel ((T × E) × R) (T × P)) (ρ : State ((T × R) × S))
    (F : Channel (((T × E) × P) × S) U) :
    (F.applyState (μ.average M ρ)).matrix =
      ∫ v, (F.applyState (idealOutput M ρ v)).matrix ∂μ.measure := by
  exact (F.map.toContinuousLinearMap.integral_comp_comm (μ.idealOutput_integrable M ρ)).symm

end DilationLaw

/-- The pointwise joint test. Universal quantification over all tester memories
and interventions is imposed outside this definition. The extra untouched
reference S may have any finite dimension. -/
def JointErrorAt (μ : DilationLaw A E) (M : Channel ((T × E) × R) (T × P))
    (Γ : Channel (T × R) ((T × E) × P)) (ε : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (ρ : State ((T × R) × S)),
    ((Γ.prod (Channel.idChannel S)).applyState ρ).normalizedTraceDistance
      (μ.average M ρ) ≤ ε

end

end QuantumSwitch
