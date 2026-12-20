import QuantumSwitch.Circuits.Batch
import QuantumSwitch.Circuits.Single
import QuantumSwitch.Stinespring.Yoshida.Physical
import QuantumSwitch.Stinespring.Port.Fidelity

/-!
# Exact parallel tasks with counted ordinary queries

A learner can prepare one normalized Choi sample from a single named
occurrence. When the full input block is available, a feedback receiver
can also obtain the common-dilation average from exactly as many named
queries as there are inputs. The protocol preserves arbitrary references.
-/

namespace QuantumSwitch

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem Learning.choi_sample (T : Register) [Nonempty T] :
    ∃ c : Circuit (Circuit.homPorts Unit T) (.of Unit) (T.tensor T) {()},
      ∀ A : Channel T T, c.run (fun _ => A.map) 1 =
        (Fintype.card T : ℂ)⁻¹ • MatrixMap.choi A.map := by
  let c := Circuit.call (Circuit.homPorts Unit T) ()
  refine ⟨(c.onRight T).pre (X := .of Unit) (stock (State.maximallyEntangled (Equiv.refl T))),
    fun A => ?_⟩
  rw [Circuit.run_pre, Circuit.run_onRight, LinearMap.comp_apply, stock_unit]
  unfold c
  rw [Circuit.run_call]
  exact Port.normalized_choi A

namespace Shannon

abbrev Block (T E : Register) (n : ℕ) :=
  Circuit (Circuit.homPorts (Fin n) T) (Register.of (Words n T))
    (Register.of (Words n (T × E))) Finset.univ

theorem parallel (T E : Register) [Nonempty E] (n : ℕ) :
    ∃ C : Block T E n, ∀ A : Channel T T, C.channel (fun _ => A) = Yoshida.batch E A n := by
  obtain ⟨c,hc⟩ := Circuit.batch_size T (Finset.univ : Finset (Fin n)) n (by simp)
  let C : Block T E n :=
    ((c.withMemory (Register.of (Yoshida.Perm n))).pre (X := Register.of (Words n T))
      (Yoshida.before T n)).post (Z := Register.of (Words n (T × E))) (Yoshida.after T E n)
  refine ⟨C, fun A => ?_⟩
  apply channel_eq_of_map_eq
  change C.run (fun _ => A.map) = _
  unfold C
  rw [Circuit.run_post, Circuit.run_pre, Circuit.run_withMemory, hc,
    Yoshida.batch_decomposition]
  rfl

theorem two_parallel (T E : Register) [Nonempty E] :
    ∃ C : Block T E 2, ∀ (A : Channel T T) (v : Dilation A E)
      (R : Type) [Fintype R] [DecidableEq R] (X : CMatrix (Words 2 T × R)),
      ((C.channel (fun _ => A)).prod (Channel.idChannel R)).map X =
        ∫ u : Dilation A E,
          ((Yoshida.product u.iso 2).prod (Channel.idChannel R)).map X
          ∂(DilationLaw.haar v).measure := by
  obtain ⟨C,hC⟩ := parallel T E 2
  refine ⟨C, fun A v R _ _ X => ?_⟩
  rw [hC]
  exact Yoshida.batch_map_ref v 2 X

end Shannon

end

end QuantumSwitch
