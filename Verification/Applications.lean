import Paper.Applications
import Paper.CommonDilation
import Verification.Audit

/-!
# S4.A–E and the applications in the Letter

These signatures exercise the interfaces with the physical query counts,
the rank promise, singular references, detector records and private memory.
-/

open QuantumSwitch QIT Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ {n k : ℕ}, 1 ≤ k → k₀ ≤ k → k ≤ (2^n)^2 →
      ∀ (T E : Register), Fintype.card T = 2^n →
        ∀ {q : ℕ} (C : DilationCircuit T E q),
          (∀ A : Channel T T, Learning.HasKraus A k → Learning.Supplies C A ε) →
            c * k ≤ (q : ℝ) :=
  Paper.learning_queries h₀ h₁

example (T : Register) [Nonempty T] :
    ∃ c : Circuit (Circuit.homPorts Unit T) (.of Unit) (T.tensor T) {()},
      ∀ A : Channel T T, c.run (fun _ => A.map) 1 =
        (Fintype.card T : ℂ)⁻¹ • MatrixMap.choi A.map :=
  Learning.choi_sample T

example (T : Register) (σ : State T) (A : Channel T T) :
    Petz.recovery σ A (A.applyState σ).matrix = σ.matrix :=
  Petz.recovery_reference σ A

example (T : Register) (x : T) (N : Channel T T) (U : ReferenceIsometry (Fin 2) (Fin 2))
    (hU : U.matrix.IsHermitian) (X : CMatrix (T × Fin 2))
    (hs : Petz.supported (N.applyState (Petz.basis x)) X) :
    Petz.recovery (Petz.reference x (Fin 2)) (N.prod (Learning.unitary U)) X =
      (Petz.basis x).matrix ⊗ₖ (U.matrix * partialTraceA X * U.matrixᴴ) :=
  Petz.recovery_self_adjoint x N U hU hs

example {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register) (x : T),
      (∀ N : Channel T T, Petz.Implements x N (Petz.one (Fin 2) x)) ∧
      (∀ N : Channel T T, ∀ C : Circuit (Petz.Oracle T (Fin 2))
        (Petz.Wire T (Fin 2)) (Petz.Wire T (Fin 2)) ∅, ¬ Petz.Implements x N C) ∧
      ∀ (E : Register) {q : ℕ} (C : DilationCircuit (T.tensor (Register.dim 2)) E q),
        d₀ ≤ Fintype.card (T × Fin 2) →
        (∀ (N : Channel T T) (U : ReferenceIsometry (Fin 2) (Fin 2)), U.matrix.IsHermitian →
          Learning.Supplies C (N.prod (Learning.unitary U)) ε) →
        c * (Fintype.card (T × Fin 2) : ℝ)^2 ≤ (q : ℝ) :=
  Paper.petz_separation h₀ h₁

example (T : Register) (ρ : State T) {α : ℝ} (ha : 0 < α) (hb : α < Real.pi/2) :
    Counting.probability (Counting.apparatus T α) ρ 1 = ((Real.sin α ^ 2 : ℝ) : ℂ) ∧
    Counting.activity ρ α = ((Real.tan α ^ 2 : ℝ) : ℂ) :=
  ⟨Counting.count ρ α,Counting.activity_eq ρ ha hb⟩

example (T E : Register) (ρ : State T) (U : Matrix.unitaryGroup (T × E) ℂ) (z : E)
    (ℓ : ℕ) :
    (Counting.history U.val z ρ.matrix ℓ).trace =
      (ρ.matrix * Counting.effect U.val z ^ (2*ℓ)).trace :=
  Counting.zero_moment U z ρ ℓ

example (T E : Register) [Nonempty E] :
    ∃ C : Shannon.Block T E 2, ∀ (A : Channel T T) (v : Dilation A E)
      (R : Type) [Fintype R] [DecidableEq R] (X : CMatrix (Words 2 T × R)),
      ((C.channel (fun _ => A)).prod (Channel.idChannel R)).map X =
        ∫ u : Dilation A E, ((Yoshida.product u.iso 2).prod (Channel.idChannel R)).map X
          ∂(DilationLaw.haar v).measure :=
  Shannon.two_parallel T E

example (Z H : Register) (f : Z → Prop) [DecidablePred f]
    (U : Matrix.unitaryGroup (Z × H) ℂ) (X : CMatrix (Z × H)) :
    U.valᴴ * (Projection.test f H * (U.val * X * U.valᴴ) * Projection.test f H) * U.val =
      Projection.selected f U * X * Projection.selected f U :=
  Projection.reverse f U X

run_cmd do
  for n in [``Visibility.environment_cross, ``Visibility.visibility_overlap, ``Visibility.interference,
      ``Visibility.mean_append, ``Visibility.mean_common, ``Visibility.mean_independent,
      ``Visibility.distinguish_plus, ``Paper.common_dilation, ``Paper.Upper.parallel_program,
      ``Extension.two_forward, ``Extension.referenced, ``Learning.product_choi,
      ``Learning.product_rank, ``Learning.kraus_iff, ``Learning.promise_iff,
      ``Learning.restrict_output, ``Learning.cost_reduction, ``Learning.arbitrary_switch,
      ``Paper.rank_promise, ``Paper.learning, ``Paper.learning_queries,
      ``Paper.full_rank, ``Learning.choi_sample, ``Petz.unitary_reversed,
      ``Petz.constant_no_inverse, ``Petz.recovery_kraus, ``Petz.recovery_trace_support,
      ``Petz.recovery_reference, ``Petz.adjoint_dilation, ``Petz.adjoint_extension,
      ``Petz.selected_eq, ``Petz.selected_tni, ``Petz.output_matrix,
      ``Petz.recovery_eq, ``Petz.recovery_self_adjoint, ``Petz.witness_output,
      ``Petz.orthogonal, ``Petz.exactly_one, ``Paper.petz_access,
      ``Paper.petz_separation, ``Counting.adjoint_invariant, ``Counting.observable_sum,
      ``Counting.observable_adjoint, ``Counting.expectation, ``Counting.zero_outcome,
      ``Counting.probabilities_sum, ``Counting.rotate_kraus, ``Counting.rotate_probability,
      ``Counting.cancellation, ``Counting.no_count, ``Counting.count,
      ``Counting.positive, ``Counting.activity_eq, ``Counting.distinct_counts,
      ``Counting.no_identification, ``Counting.select_trace, ``Counting.activity_remainder,
      ``Counting.weak_coupling, ``Counting.block_adjoint, ``Counting.history_eq,
      ``Counting.zero_moment, ``Shannon.coherent, ``Shannon.marginal,
      ``Shannon.two_parallel, ``Projection.test_eq, ``Projection.select_entry,
      ``Projection.selected_adjoint, ``Projection.selected_square, ``Projection.reverse] do
    Verification.checkTheorem n
