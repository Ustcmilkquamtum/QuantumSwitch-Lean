import Accuracy.Optimal.Shared.Mixed.Letters
import Accuracy.Optimal.Shared.Mixed.Join
import Accuracy.Optimal.Shared.Mixed.Tensor

/-! # Simultaneous presentation of any finite list of bounded-degree functions -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed
open Lower Lower.Frame

variable {E I : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}

theorem present {f : Haar.Frame E → ℂ} (hf : Mixed n f) :
    ∃ P : Chart E n, ∃ u, P.eval u = f := by
  induction hf with
  | const n z =>
    let C := Chart.constant (E:=E) n z
    exact ⟨C,_,C.eval_single ()⟩
  | entry i j => exact ⟨Chart.direct i,_,(Chart.direct i).eval_single j⟩
  | conj_entry i j => exact ⟨Chart.dual i,_,(Chart.dual i).eval_single j⟩
  | add _ _ hf hg =>
    obtain ⟨P,u,rfl⟩ := hf
    obtain ⟨Q,v,rfl⟩ := hg
    exact ⟨P.join Q,_,P.join_eval Q u v⟩
  | mul _ _ hf hg =>
    obtain ⟨P,u,rfl⟩ := hf
    obtain ⟨Q,v,rfl⟩ := hg
    exact ⟨P.tensor Q,_,P.tensor_eval Q u v⟩
  | mono _ h hf =>
    obtain ⟨P,u,rfl⟩ := hf
    exact ⟨P.raise h,u,rfl⟩

theorem present_finset (s : Finset I) {f : I → Haar.Frame E → ℂ} (hf : ∀ i, Mixed n (f i)) :
    ∃ P : Chart E n, ∀ i ∈ s, ∃ u, P.eval u = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Chart.constant n 0,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,v,hQ⟩ := (hf a).present
    refine ⟨P.join Q,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨Sum.elim 0 v,?_⟩
      simp only [Chart.join_eval,Chart.eval_zero,zero_add,hQ]
    obtain ⟨u,hu⟩ := hP i hi
    refine ⟨Sum.elim u 0,?_⟩
    simp only [Chart.join_eval,Chart.eval_zero,add_zero,hu]

theorem simultaneous [Fintype I] {f : I → Haar.Frame E → ℂ} (hf : ∀ i, Mixed n (f i)) :
    ∃ P : Chart E n, ∃ u : I × P.R → ℂ, ∀ i, P.eval (fun x => u (i,x)) = f i := by
  obtain ⟨P,hP⟩ := present_finset Finset.univ hf
  choose u hu using (fun i => hP i (Finset.mem_univ _))
  exact ⟨P,fun p => u p.1 p.2,hu⟩

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed
