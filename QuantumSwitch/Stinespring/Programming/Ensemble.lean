import QuantumSwitch.Stinespring.Programming.Decode
import QuantumSwitch.Stinespring.ProgramError
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The common-dilation program and the joint error estimate

The hypotheses used here concern the prepared state only. In particular,
no approximation guarantee on either slot is a premise. The processor
is explicitly independent of the unknown channel and the hidden draw.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E R P : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  {A : Channel T T}

abbrev Bank (T E : Type) (L : ℕ) := TensorPower (Fin 2 × (T × E)) L

/-- One of two equal batches at fixed dilation and phase. -/
def samples (V₀ : ReferenceIsometry T (T × E)) (L : ℕ) (v : Dilation A E)
    (θ : ℝ) : State (Bank T E L) := (sample V₀ v.iso θ).tensorPower L

variable (V₀ : ReferenceIsometry T (T × E))

omit [Nonempty T] in
theorem conditional_continuous : Continuous
    (fun p : Dilation A E × ℝ => conditionalMatrix V₀ p.1.iso p.2) := by
  apply continuous_matrix
  rintro ⟨c,z⟩ t
  have hz : Continuous (fun p : Dilation A E × ℝ => p.1.iso.matrix z t) :=
    (Dilation.continuous_matrix.matrix_elem z t).comp continuous_fst
  have hp : Continuous (fun p : Dilation A E × ℝ => phase (-p.2)) := by
    unfold phase
    fun_prop
  simp only [conditionalMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    flagged_entry]
  apply Continuous.add
  · exact (continuous_const.mul hp).mul continuous_const
  · by_cases hc : c = 1
    · simp only [hc, ite_true]
      exact continuous_const.mul hz
    · simp only [ite_eq_right hc]
      exact continuous_const

theorem sample_continuous : Continuous
    (fun p : Dilation A E × ℝ => (sample V₀ p.1.iso p.2).matrix) := by
  have h := conditional_continuous (A := A) V₀
  simp_rw [sample_matrix]
  exact (continuous_const (y := (((Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ))).smul
    (h.matrix_mul h.matrix_conjTranspose)

private theorem continuous_product {Ω X Y : Type} [TopologicalSpace Ω]
    {f : Ω → CMatrix X} {g : Ω → CMatrix Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => Matrix.kronecker (f p) (g p)) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact (hf.matrix_elem i k).mul (hg.matrix_elem j l)

theorem samples_continuous (L : ℕ) : Continuous
    (fun p : Dilation A E × ℝ => (samples V₀ L p.1 p.2).matrix) := by
  induction L with
  | zero => exact continuous_const (y := State.unit.matrix)
  | succ n ih => exact continuous_product (sample_continuous V₀) ih

theorem pair_continuous (L : ℕ) : Continuous
    (fun p : Dilation A E × ℝ => Program.pairMatrix (samples V₀ L) p.1 p.2) :=
  continuous_product (samples_continuous V₀ L) (samples_continuous V₀ L)

private theorem state_integrable {Ω X : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [Fintype X] [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (f : Ω → State X) (h : Continuous (fun p => (f p).matrix)) :
    Integrable (fun p => (f p).matrix) ν := by
  refine (integrable_const (μ := ν) ‖(1 : CMatrix X)‖).mono'
    h.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h' := State.norm_le_trace_re_mul_norm_one_of_posSemidef (f p).pos
  simpa only [(f p).trace_eq_one, Complex.one_re, one_mul] using h'

variable (μ : DilationLaw A E) (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [Nonempty T] in
private theorem integrable_fixed_phase {X : Type} [Fintype X] [DecidableEq X]
    (f : Dilation A E → ℝ → State X)
    (h : Continuous (fun p : Dilation A E × ℝ => Program.pairMatrix f p.1 p.2))
    (v : Dilation A E) : Integrable (Program.pairMatrix f v) ν := by
  have hv : Continuous (fun θ => Program.pairMatrix f v θ) :=
    h.comp ((continuous_const (y := v)).prodMk continuous_id)
  exact state_integrable (ν := ν) (fun θ => (f v θ).prod (f v θ)) hv

theorem pair_integrable_phase (L : ℕ) (v : Dilation A E) :
    Integrable (Program.pairMatrix (samples V₀ L) v) ν :=
  integrable_fixed_phase ν (samples V₀ L) (pair_continuous V₀ L) v

set_option maxHeartbeats 800000 in
theorem pair_integrable_dilation (L : ℕ) :
    Integrable (fun v => ∫ θ, Program.pairMatrix (samples V₀ L) v θ ∂ν) μ.measure := by
  have h : Integrable
      (fun p : Dilation A E × ℝ => Program.pairMatrix (samples V₀ L) p.1 p.2)
      (μ.measure.prod ν) :=
    state_integrable (ν := μ.measure.prod ν) (X := Bank T E L × Bank T E L)
      (fun p => (samples V₀ L p.1 p.2).prod (samples V₀ L p.1 p.2)) (pair_continuous V₀ L)
  exact h.integral_prod_left

/-- The exact resource matrix used by the two calls. -/
def programMatrix (L : ℕ) : CMatrix (Bank T E L × Bank T E L) :=
  ∫ v, ∫ θ, Program.pairMatrix (samples V₀ L) v θ ∂ν ∂μ.measure

/-- For each L > 0, arbitrary intervention, and any common phase law. -/
theorem joint_error {L : ℕ} (hL : 0 < L) (p : Channel Unit (Bank T E L × Bank T E L))
    (hp : p.map 1 = programMatrix V₀ μ ν L) (M : Channel ((T × E) × R) (T × P)) :
    JointErrorAt μ M (Program.joint p (retrieve V₀ L) M)
      (2 * π^2 * (Fintype.card T : ℝ)^2 / L + 2 * π^2 * (Fintype.card T : ℝ)^2 / L) :=
  Program.jointError_of_program μ ν p (retrieve V₀ L) (samples V₀ L)
    (pair_integrable_phase V₀ ν L) (pair_integrable_dilation V₀ μ ν L) hp
    (fun v θ => retrieval_error V₀ v.iso θ hL) M

/-- The integer batch size of Theorem S3.2 yields the prescribed joint error. -/
theorem joint_error_batch {ε : ℝ} (hε : 0 < ε)
    (p : Channel Unit (Bank T E (batch (Fintype.card T) ε) × Bank T E (batch (Fintype.card T) ε)))
    (hp : p.map 1 = programMatrix V₀ μ ν (batch (Fintype.card T) ε))
    (M : Channel ((T × E) × R) (T × P)) :
    JointErrorAt μ M (Program.joint p (retrieve V₀ (batch (Fintype.card T) ε)) M) ε := by
  have hd : 0 < (Fintype.card T : ℝ) := by positivity
  intro S _ _ ρ
  exact (joint_error V₀ μ ν (batch_pos hd hε) p hp M S ρ).trans (two_calls_bound hd hε)

end

end QuantumSwitch.DME
