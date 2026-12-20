import QuantumSwitch.Stinespring.Reference.Wires

/-! # External references through a general adaptive two-stage provider -/

open QIT
noncomputable section
namespace QuantumSwitch.JointReference

open Circuit

variable {I : Type} [DecidableEq I] {p : I → Ports}
  {T W X : Register} {Ω : Finset I}
  (A : Circuit.Boxes p) (R P : Register) (M : Channel (W × R) (T × P))

theorem joint_handoff (H : Register) (D : Channel X (W × H))
    (next : Circuit p (T.tensor H) W Ω) :
    ((Provider.handoff H D next).joint A R P M).map =
      ((extend P (next.run (fun i => (A i).map))).comp (intervene H M.map)).comp
        (extend R D.map) := by
  simp only [Provider.joint,channel,Provider.interact,run_pre,run_castSlots,run_seq,
    Provider.run_between,run_withMemory]
  rfl

theorem joint_query (s : I) (hs : s ∉ Ω) (K : Register)
    (next : Provider p T W ((p s).output.tensor K) Ω) :
    ((Provider.query s hs K next).joint A R P M).map =
      (next.joint A R P M).map.comp (extend R (extend K (A s).map)) := by
  simp only [Provider.joint,channel,Provider.interact,run_pre,run_castSlots,run]
  rw [extend_twice R K]
  rfl

theorem joint_branch {J : Type} [Fintype J] {Z : J → Register}
    (H : Instrument X Z) (next : ∀ i, Provider p T W (Z i) Ω) :
    ((Provider.branch H next).joint A R P M).map =
      ∑ i, ((next i).joint A R P M).map.comp (extend R (H.op i)) := rfl

/-- The same identity works for every possible time of the handoff,
including history-dependent choices. -/
theorem joint_enlarge (S : Type) [Fintype S] [DecidableEq S]
    (c : Provider p T W X Ω) :
    (c.joint A (R.tensor (.of S)) (P.tensor (.of S)) (enlarge S M)).map =
      augment S (c.joint A R P M).map := by
  induction c with
  | handoff H D next =>
    rw [joint_handoff,joint_handoff,augment_comp,augment_comp,
      augment_memory,augment_memory,augment_intervene,enlarge_map]
  | query s hs K next ih =>
    rw [joint_query,joint_query,augment_comp,augment_memory,ih]
  | branch H next ih =>
    rw [joint_branch,joint_branch,augment_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [augment_comp,augment_memory,ih i]

end QuantumSwitch.JointReference
