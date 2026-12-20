import QuantumSwitch.Stinespring.Programming.Conditional
import QuantumSwitch.Stinespring.Programming.Iteration

/-!
# A complete programmed call

Encoding and discarding the flag turn an exact reflection into the
isometric channel. Replacing this reflection by the sample processor
proves the one-use estimate uniformly on entangled inputs. The physical
retrieval depends on the known encoder, the dimension, and the batch size.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

variable {T Z K : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  [Fintype K] [DecidableEq K]

theorem discard_flag (b : Fin 2) (V : ReferenceIsometry T Z) (X : CMatrix T) :
    partialTraceA ((flagged b V).matrix * X * (flagged b V).matrixᴴ) =
      V.matrix * X * V.matrixᴴ := by
  ext i j
  unfold partialTraceA
  rw [Finset.sum_eq_single b]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  · intro a _ ha
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ha]
  · simp

omit [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem discard_phase (F : Matrix Z T ℂ) (X : CMatrix T) (θ : ℝ) :
    (-(phase θ • F)) * X * (-(phase θ • F))ᴴ = F * X * Fᴴ := by
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (star (phase θ)), phase_mul_star, one_smul]

def encode (V₀ : ReferenceIsometry T Z) : Channel T (Fin 2 × Z) :=
  Channel.ofReferenceIsometry (flagged 0 V₀)

theorem encode_map (V₀ : ReferenceIsometry T Z) (X : CMatrix T) :
    (encode V₀).map X = (flagged 0 V₀).matrix * X * (flagged 0 V₀).matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply _ _

/-- Exact decoding of a projector reflection. The flag is the only register
discarded here. In particular Z may comprise both target and environment. -/
theorem exact_decode (V₀ V : ReferenceIsometry T Z) (θ : ℝ) :
    (Channel.traceOutLeft (Fin 2) Z).comp
      ((ideal _ (isProjection V₀ V θ) π).comp (encode V₀)) =
      Channel.ofReferenceIsometry V := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  change partialTraceA (((ideal _ (isProjection V₀ V θ) π).comp (encode V₀)).map X) =
    MatrixMap.ofReferenceIsometry V X
  rw [comp_isometry (encode_map V₀) (ideal_map (isProjection V₀ V θ) π), rotation_pi,
    Matrix.neg_mul, reflect_input, discard_phase, discard_flag, MatrixMap.ofReferenceIsometry_apply]

/-- Encode the target before running a given processor and discard the flag
afterwards. The program K is passed into the processor untouched. -/
def wrap (V₀ : ReferenceIsometry T Z) (D : Channel ((Fin 2 × Z) × K) (Fin 2 × Z)) :
    Channel (T × K) Z :=
  (Channel.traceOutLeft (Fin 2) Z).comp
    (D.comp ((encode V₀).prod (Channel.idChannel K)))

theorem wrap_decode (V₀ : ReferenceIsometry T Z)
    (D : Channel ((Fin 2 × Z) × K) (Fin 2 × Z)) (ω : State K) :
    Program.decode (wrap V₀ D) ω =
      (Channel.traceOutLeft (Fin 2) Z).comp ((Program.decode D ω).comp (encode V₀)) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Program.decode_map, wrap, Wires.comp_map, Wires.comp_map, prod_id_map]
  conv_rhs => rw [Wires.comp_map, Wires.comp_map, Program.decode_map]

/-- Known retrieval circuit for one block of samples. -/
def retrieve (V₀ : ReferenceIsometry T Z) (L : ℕ) :
    Channel (T × TensorPower (Fin 2 × Z) L) Z :=
  wrap V₀ (series (Fin 2 × Z) (angle (Fintype.card T) L) L)

/-- The single-call bound from S3, with an arbitrary supplied isometry and
phase. The circuit itself has no parameter for either unknown. -/
theorem retrieval_error [Nonempty T] (V₀ V : ReferenceIsometry T Z) (θ : ℝ)
    {L : ℕ} (hL : 0 < L) :
    CompleteBound (Program.decode (retrieve V₀ L) ((sample V₀ V θ).tensorPower L))
      (Channel.ofReferenceIsometry V) (2 * π^2 * (Fintype.card T : ℝ)^2 / L) := by
  have hd : 1 ≤ (Fintype.card T : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty T)
  have h := series_error (sample V₀ V θ) (isProjection V₀ V θ) (sample_matrix V₀ V θ) hd hL
  have hw := (h.pre (encode V₀)).post (Channel.traceOutLeft (Fin 2) Z)
  rw [exact_decode] at hw
  rw [retrieve, wrap_decode]
  exact hw

end

end QuantumSwitch.DME
