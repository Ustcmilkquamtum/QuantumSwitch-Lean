import Paper.Lower.Flags.Observable
import QuantumSwitch.Circuits.Schedule

/-!
# A common disjoint pair of query lists for every choice of channels
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {T : Register} {M N q : ℕ} {ε : ℝ}

theorem schedule [Nonempty T] (C : SwitchCircuit T M N) (hq : M + N ≤ q) :
    ∃ (c : Comb T T.controlled T.controlled (2*q)) (A B : Finset (Fin (2*q))),
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = q ∧ B.card = q ∧
      ∀ W V : Channel T T, c.run (fun i => if i ∈ A then W.map else V.map) =
        (C.output W V).map := by
  obtain ⟨c,hc⟩ := C.schedule (Classical.arbitrary T) hq
  let A := Finset.univ.filter (fun i : Fin (2*q) => i.val % 2 = 0)
  have ha : A.card = q := by
    have h : (Finset.univ : Finset (Fin q)).card = A.card := by
      refine Finset.card_bij (fun i _ => (⟨2*i.val,by omega⟩ : Fin (2*q))) ?_ ?_ ?_
      · intro i _
        simp [A]
      · intro i _ j _ h
        have := congrArg Fin.val h
        exact Fin.ext (by change 2*i.val = 2*j.val at this; omega)
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val/2,by omega⟩,Finset.mem_univ _,Fin.ext (by simp; omega)⟩
    simpa using h.symm
  have hb : Aᶜ.card = q := by
    rw [Finset.card_compl,ha,Fintype.card_fin]
    omega
  refine ⟨c,A,Aᶜ,disjoint_compl_right,by simp,ha,hb,?_⟩
  intro W V
  rw [← hc W V]
  apply congrArg c.run
  funext i
  by_cases hi : i.val % 2 = 0 <;> simp [A,Comb.alternating,hi]

end

end QuantumSwitch.Paper.Lower.Flags
