import QuantumSwitch.Stinespring.Port.First

/-!
# A common random first use and a stored second use

The first use of the sampled dilation is exact. The second is retrieved
after the intervention. The single retrieval error therefore bounds the
joint error without a second contribution.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {T E R P : Type} [Fintype T] [DecidableEq T]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  (M : POVM (Fin n) (Sender T n)) (χ : State (Memory T T n))
  (N : Channel ((T × E) × R) (T × P))

def joint (D : Channel (Words (n+1) T) (Words (n+1) (T × E))) :
    Channel (T × R) ((T × E) × P) :=
  ((retrieve M (T × E)).prod (Channel.idChannel P)).comp
    ((Program.between (Memory T (T × E) n) N).comp
      ((first χ D).prod (Channel.idChannel R)))

theorem joint_fixed (V : ReferenceIsometry T (T × E)) :
    joint M χ N (Yoshida.product V (n+1)) =
      (((Channel.ofReferenceIsometry V).comp (Program.decode (retrieve M T) χ)).prod
        (Channel.idChannel P)).comp
        (N.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel R))) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [joint, Wires.comp_map, Wires.comp_map, first_mem, Program.between_carry,
    Program.retrieve_carry, retrieval]
  rfl

def beforeTest (R : Type) [Fintype R] [DecidableEq R] :
    Channel (T × R) (Words (n+1) T × Words n T × R) :=
  (Channel.reindex (Equiv.prodAssoc (Words (n+1) T) (Words n T) R)).comp
    ((withInput χ).prod (Channel.idChannel R))

def afterTest :
    Channel (Words (n+1) (T × E) × Words n T × R) ((T × E) × P) :=
  ((retrieve M (T × E)).prod (Channel.idChannel P)).comp
    ((Program.between (Memory T (T × E) n) N).comp
      (((unbundle T (T × E) n).prod (Channel.idChannel R)).comp
        (Channel.reindex (Equiv.prodAssoc (Words (n+1) (T × E)) (Words n T) R).symm)))

theorem joint_process (D : Channel (Words (n+1) T) (Words (n+1) (T × E))) :
    joint M χ N D = Yoshida.process (beforeTest χ R) (afterTest M N) D := by
  rw [joint, first, Yoshida.process, prod_id_comp, prod_id_comp, prod_id_assoc]
  rfl

variable {M χ} {ε : ℝ}

theorem Accurate.fixed (h : Accurate M χ ε) (V : ReferenceIsometry T (T × E)) :
    CompleteBound (joint M χ N (Yoshida.product V (n+1))) (commonUse V N) ε := by
  rw [joint_fixed]
  have hr := h.retrieval (Channel.ofReferenceIsometry V)
  rw [Port.retrieval] at hr
  exact (hr.prod_id P).pre (N.comp ((Channel.ofReferenceIsometry V).prod (Channel.idChannel R)))

variable [Nonempty E] {A : Channel T T}

set_option maxHeartbeats 800000 in
theorem Accurate.joint_error (h : Accurate M χ ε) (v : Dilation A E) :
    JointErrorAt (DilationLaw.haar v) N (joint M χ N (Yoshida.batch E A (n+1))) ε := by
  intro S _ _ ρ
  rw [joint_process]
  refine state_distance_of_mean_le
    (f := fun u : Dilation A E =>
      (((Yoshida.process (beforeTest χ R) (afterTest M N) (Yoshida.product u.iso (n+1))).prod
        (Channel.idChannel S)).applyState ρ))
    (g := DilationLaw.idealOutput N ρ)
    (Yoshida.process_ref_integrable (beforeTest χ R) (afterTest M N) v ρ)
    ((DilationLaw.haar v).idealOutput_integrable N ρ)
    (Yoshida.process_ref_mean (beforeTest χ R) (afterTest M N) v ρ)
    ((DilationLaw.haar v).average_matrix N ρ) ?_
  apply Filter.Eventually.of_forall
  intro u
  rw [← joint_process]
  exact h.fixed N u.iso S ρ

end

end QuantumSwitch.Port
