import QuantumSwitch.QueryComplexity.Parallel
import QuantumSwitch.QueryComplexity.Dilation
import QuantumSwitch.Stinespring.Resources.Exact

/-!
# A parallel upper bound in every dimension

The explicit program includes the permutation memory of the physical
twirling channel. Neither input channel is available to the constructor.
-/

open QIT Real
noncomputable section
namespace QuantumSwitch.Paper.Upper

variable {ε : ℝ}

def queries (d : ℕ) (ε : ℝ) : ℕ := 2 * ⌈4 * π ^ 2 * (d : ℝ) ^ 2 / ε⌉₊

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1100000 in
theorem parallel_program (T : Register) [Nonempty T] (hε : 0 < ε) :
    ∃ p : ParallelProgram T (T.tensor T) (queries (Fintype.card T) ε),
      p.Simulates (canonical T) ε := by
  let L := DME.batch (Fintype.card T) ε
  obtain ⟨R₀,U,V,h⟩ := DME.program_exact (T := T) L
  let H := Register.of (DME.Bank T (T × T) L)
  refine ⟨⟨R₀,H,U,V,DME.retrieve (DME.known T) L⟩, ?_⟩
  intro A R P M
  exact DME.joint_error_batch (DME.known T) (DilationLaw.canonicalHaar A) DME.angleLaw hε
    (V.comp (((A.tensorPower (2*L)).prod (Channel.idChannel R₀)).comp U)) (h A) M

theorem dilation (T : Register) [Nonempty T] (hε : 0 < ε) :
    D T ε ≤ ↑(queries (Fintype.card T) ε) := by
  obtain ⟨p,hp⟩ := parallel_program T hε
  exact hp.cost

theorem parallel_switch (T : Register) [Nonempty T] (hε : 0 < ε) :
    ∃ (p : ParallelProgram T (T.tensor T) (queries (Fintype.card T) ε))
      (φ : PureVector T), ∀ A B : Channel T T,
        CompleteBound (p.switch φ A B) (qSwitch A B) ε := by
  obtain ⟨p,hp⟩ := parallel_program T hε
  exact ⟨p,basisVector (T := T) (Classical.arbitrary T), hp.switch_bound _⟩

theorem one_query (T : Register) [Nonempty T] (hε : 0 < ε) :
    OneFeasible T ε (queries (Fintype.card T) ε + 1) := by
  obtain ⟨p,hp⟩ := parallel_program T hε
  exact hp.one (basisVector (T := T) (Classical.arbitrary T))

theorem one_bound (T : Register) [Nonempty T] (hε : 0 < ε) :
    Qone T ε ≤ ((queries (Fintype.card T) ε + 1 : ℕ) : ℕ∞) :=
  minimumCost_le (one_query T hε)

theorem switch_bound (T : Register) [Nonempty T] (hε : 0 < ε) :
    QuantumSwitch.Q T ε ≤ ((queries (Fintype.card T) ε + 1 : ℕ) : ℕ∞) :=
  (Q_le_Qone T ε).trans (one_bound T hε)

theorem finite_switch (T : Register) [Nonempty T] (hε : 0 < ε) :
    QuantumSwitch.Q T ε < ⊤ :=
  (switch_bound T hε).trans_lt (ENat.natCast_lt_top _)

/-- S3.2. The stronger, dimension-independent construction above is used
again in S3.10. -/
theorem qubits (n : ℕ) (hε : 0 < ε) (_he : ε ≤ 1) :
    let d := 2 ^ n
    ∃ (p : ParallelProgram (.dim d) ((Register.dim d).tensor (.dim d))
        (2 * ⌈4 * π ^ 2 * (d : ℝ) ^ 2 / ε⌉₊)) (φ : PureVector (Fin d)),
      ∀ A B : Channel (Fin d) (Fin d), CompleteBound (p.switch φ A B) (qSwitch A B) ε := by
  let d : ℕ := 2 ^ n
  have : Nonempty (Fin d) := ⟨⟨0, by unfold d; positivity⟩⟩
  have hc : Fintype.card (Register.dim d) = d := Fintype.card_fin d
  have h := parallel_switch (.dim d) hε
  rw [hc] at h
  exact h

end QuantumSwitch.Paper.Upper
