import QuantumSwitch.Stinespring.Applications.Learning.Coordinates

/-!
# Any dyadic register admits the rank-reduction circuit
-/

namespace QuantumSwitch.Learning

open QIT Matrix Wires

noncomputable section

variable {S T D H E : Register} {q k : ℕ} {ε : ℝ}

def replaceCoordinates (e : S ≃ D) (q : ℕ) :
    Circuit.Replacement (Circuit.homPorts (Slots q 1) D)
      (Circuit.homPorts (Slots q 1) S) :=
  fun s => ((Circuit.call (Circuit.homPorts (Slots q 1) S) s).pre (X := D)
    (Channel.reindex e.symm)).post (Z := D) (Channel.reindex e)

def changeCoordinates (e : S ≃ D) (c : SwitchCircuit D q 1) : SwitchCircuit S q 1 :=
  ((c.substitute (replaceCoordinates e q)).pre (X := S.controlled)
    (Channel.reindex (Equiv.prodCongr (Equiv.refl (Fin 2)) e))).post
    (Z := S.controlled) (Channel.reindex (Equiv.prodCongr (Equiv.refl (Fin 2)) e).symm)

theorem change_output (e : S ≃ D) (c : SwitchCircuit D q 1) (A B : Channel S S) :
    SwitchCircuit.output (changeCoordinates e c) A B =
      relabel (Equiv.prodCongr (Equiv.refl (Fin 2)) e).symm
        (SwitchCircuit.output c (relabel e A) (relabel e B)) := by
  let F := DilationCircuit.binary S q A B
  let G := DilationCircuit.binary D q (relabel e A) (relabel e B)
  have he : (fun s => (replaceCoordinates e q s).run (fun i => (F i).map)) =
      (fun s => (G s).map) := by
    funext s
    rw [replaceCoordinates,Circuit.run_post,Circuit.run_pre,Circuit.run_call]
    cases s <;> rfl
  apply channel_eq_of_map_eq
  change (changeCoordinates e c).run (fun i => (F i).map) = _
  rw [changeCoordinates,Circuit.run_post,Circuit.run_pre,Circuit.run_substitute,he]
  rfl

theorem change_bound [Nonempty D] (e : S ≃ D) {c : DilationCircuit D E q}
    (h : RankPromised c k ε) (A B : Channel S S) (ha : (MatrixMap.choi A.map).rank ≤ k) :
    CompleteBound (SwitchCircuit.output
      (changeCoordinates e (DilationCircuit.toSwitch c
        (basisVector (T := D) (Classical.arbitrary D)))) A B) (qSwitch A B) ε := by
  let f := Equiv.prodCongr (Equiv.refl (Fin 2)) e
  let φ := basisVector (T := D) (Classical.arbitrary D)
  have hi := ((h (relabel e A) ((relabel_rank e A).le.trans ha)).switch φ (relabel e B))
  have ht : CompleteBound (relabel f.symm (SwitchCircuit.output
        (DilationCircuit.toSwitch c φ) (relabel e A) (relabel e B)))
      (relabel f.symm (qSwitch (relabel e A) (relabel e B))) ε :=
    (hi.pre (Channel.reindex f)).post (Channel.reindex f.symm)
  rw [← relabel_switch,relabel_inverse] at ht
  rw [change_output]
  exact ht

theorem arbitrary_switch [Nonempty T] [Nonempty H] [Nonempty D]
    (e : (T.tensor H) ≃ D) {c : DilationCircuit D E q} (h : RankPromised c k ε)
    (hk : Fintype.card T ^ 2 ≤ k) :
    ∃ s : SwitchCircuit T q 1, s.Simulates ε := by
  let σ := (basisVector (T := H) (Classical.arbitrary H)).state
  let φ := basisVector (T := D) (Classical.arbitrary D)
  let r := changeCoordinates (S := T.tensor H) e (DilationCircuit.toSwitch c φ)
  refine ⟨reduce (T := T) (H := H) σ r,?_⟩
  intro A B
  have hr : (MatrixMap.choi (A.prod (Channel.idChannel H)).map).rank ≤ k :=
    (identity_rank A H).le.trans ((rank_le A).trans hk)
  have ht := ((change_bound (S := T.tensor H) e h _ (B.prod (Channel.idChannel H)) hr).pre
    (addTarget T σ)).post (dropTarget T H)
  rw [recover_switch] at ht
  rw [reduce_output]
  exact ht

end

end QuantumSwitch.Learning
