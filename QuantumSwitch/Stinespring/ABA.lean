import QuantumSwitch.Stinespring.Factorization

/-!
# Recovery of the complete switch from two successive uses

This is Supplemental Lemma S3.1 of arXiv:2611.10615v5. The conclusion is a
channel equality on the entire control and target. The stronger pointwise
statement on reference-extended inputs is included explicitly.
-/

namespace QuantumSwitch.ABA

open QIT Matrix
open QuantumSwitch.Wires

noncomputable section

universe u v w x

variable {T : Type u} {E : Type v}
variable [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

/-- Same circuit with all environment and auxiliary outputs retained. -/
def joint (φ : PureVector T) (VA : Channel T (T × E)) (B : Channel T T) :
    Channel (Fin 2 × T) ((Fin 2 × T) × (E × (T × E))) :=
  (Channel.reindex (exchange T E)).comp
    ((Channel.reindex (restore T E)).comp
      ((VA.prod (Channel.idChannel ((Fin 2 × T) × E))).comp
        ((afterB T E).comp
          ((B.prod (Channel.idChannel ((Fin 2 × T) × E))).comp
            ((beforeB T E).comp
              ((VA.prod (Channel.idChannel (Fin 2 × T))).comp (prepare φ)))))))

theorem circuit_map (φ : PureVector T) (VA : Channel T (T × E)) (B : Channel T T)
    (X : CMatrix (Fin 2 × T)) :
    (circuit φ VA B).map X = partialTraceB ((joint φ VA B).map X) := rfl

private theorem permutation_map {A : Type w} {B : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (X : CMatrix A) :
    (Channel.reindex e).map X = (ReferenceIsometry.ofEquiv e).matrix * X *
      (ReferenceIsometry.ofEquiv e).matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply (ReferenceIsometry.ofEquiv e) X

variable (φ : PureVector T) (V : ReferenceIsometry T (T × E)) (B : Channel T T)

/-- Up to the input of B the circuit consists only of isometries. -/
theorem upToB_map (X : CMatrix (Fin 2 × T)) :
    ((beforeB T E).comp
      (((Channel.ofReferenceIsometry V).prod (Channel.idChannel (Fin 2 × T))).comp
        (prepare φ))).map X = preB φ V * X * (preB φ V)ᴴ := by
  have hφ : ∀ Y, (prepare φ).map Y = (prepareIso φ).matrix * Y * (prepareIso φ).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (prepareIso φ)
  exact comp_isometry (comp_isometry hφ (prod_id_isometry (Fin 2 × T) V))
    (permutation_map (routeBeforeB T E)) X

/-- One Kraus label j for the one ordinary query. The two isometry slots
share V, and the environment of the early slot is left in memory. -/
theorem joint_map_ofKraus {J : Type w} [Fintype J] {L : J → CMatrix T}
    (hB : B.map = MatrixMap.ofKraus L) :
    (joint φ (Channel.ofReferenceIsometry V) B).map =
      MatrixMap.ofKraus (fun j => postExchange φ V (L j)) := by
  have hmid := pre_isometry (upToB_map φ V)
    (prod_id_ofKraus ((Fin 2 × T) × E) B hB)
  have hr := post_isometry hmid (permutation_map (routeAfterB T E))
  have hl := post_isometry hr (prod_id_isometry ((Fin 2 × T) × E) V)
  have hu := post_isometry hl (permutation_map (restore T E))
  exact post_isometry hu (permutation_map (exchange T E))

/-- The partial trace of the joint amplitude sum is the switched Kraus sum.
Only the normalization of Vφ is used when tracing out the auxiliary factor. -/
theorem discarded_output {J : Type w} [Fintype J] {L : J → CMatrix T}
    (hB : B.map = MatrixMap.ofKraus L) (X : CMatrix (Fin 2 × T)) :
    partialTraceB ((joint φ (Channel.ofReferenceIsometry V) B).map X) =
      switchMap (slice V.matrix) L X := by
  rw [joint_map_ofKraus φ V B hB]
  simp_rw [factor]
  exact trace_withFactor_family (fun i j => switchOp (slice V.matrix i) (L j))
    (pushPure V φ) X

/-- Supplemental Lemma S3.1. The two uses of the same Stinespring isometry
and one intervening query implement the channel on the complete input space. -/
theorem circuit_exact :
    circuit φ (Channel.ofReferenceIsometry V) B = qSwitch V.outputChannel B := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [circuit_map, discarded_output φ V B B.map_eq_ofKraus,
    qSwitch_map_eq_ofKraus V.outputChannel B (outputChannel_slices V) B.map_eq_ofKraus]
  rfl

/-- A stated input channel can be realized by any of its Stinespring
isometries in any common environment basis. -/
theorem circuit_exact_of_dilation (A : Channel T T) (hV : V.outputChannel = A) :
    circuit φ (Channel.ofReferenceIsometry V) B = qSwitch A B := by
  rw [circuit_exact, hV]

/-- Explicit reference extension on arbitrary matrices, in particular mixed
states entangled with an arbitrary finite system. -/
theorem circuit_exact_with_reference {R : Type w} [Fintype R] [DecidableEq R]
    (X : CMatrix ((Fin 2 × T) × R)) :
    ((circuit φ (Channel.ofReferenceIsometry V) B).prod (Channel.idChannel R)).map X =
      ((qSwitch V.outputChannel B).prod (Channel.idChannel R)).map X := by
  rw [circuit_exact]

/-- The off-diagonal block retains a common pair of Kraus labels, as in
the crossed contraction in Supplemental Section S3.B. -/
theorem circuit_crossed {J : Type w} [Fintype J] {L : J → CMatrix T}
    (hB : B.map = MatrixMap.ofKraus L) (X : CMatrix (Fin 2 × T)) :
    controlBlock ((circuit φ (Channel.ofReferenceIsometry V) B).map X) 0 1 =
      ∑ i, ∑ j, L j * slice V.matrix i * controlBlock X 0 1 * (slice V.matrix i * L j)ᴴ := by
  rw [circuit_exact]
  exact qSwitch_block_zero_one V.outputChannel B (outputChannel_slices V) hB X

end

end QuantumSwitch.ABA
