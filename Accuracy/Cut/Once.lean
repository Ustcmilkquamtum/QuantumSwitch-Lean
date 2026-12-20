import Accuracy.Cut.Exposure
import Accuracy.Cut.Wrong

/-!
# The same pre- and post-processing for every single-B experiment
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score Circuit

variable {T R X J : Register} {I : Type} [Fintype I] [DecidableEq I]

theorem reset_trace (u : T) (E : CMatrix T) (ρ : CMatrix (T × R)) :
    (MatrixMap.kron (outcome u E) (Channel.idChannel R).map ρ).trace =
      ((E ⊗ₖ (1 : CMatrix R)) * ρ).trace := by
  rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.trace_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases i with ⟨i,r⟩
  rcases j with ⟨j,s⟩
  have he : Matrix.single (i,r) (j,s) (ρ (i,r) (j,s)) =
      ρ (i,r) (j,s) • Matrix.single (i,r) (j,s) (1 : ℂ) := by simp
  rw [he,map_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
    single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
    Matrix.kronecker,
    ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.trace_kronecker,
    outcome_trace,(Channel.idChannel R).tracePreserving,Matrix.one_mul]

theorem pick_visible {Z : Type} [Fintype Z] (E : CMatrix T) (M : Z → Matrix (T × R) X ℂ)
    (P : Matrix X I ℂ) :
    pick E (visible (sheet fun z => M z * P)) =
      pick (E ⊗ₖ (1 : CMatrix R)) (reference (MatrixMap.ofKraus M) P) := by
  rw [visible_sheet,reference_kraus,pick_sum,pick_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pick_sum]
  ext i j
  simp [Matrix.sum_apply,pick_entry,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,pure]
  exact Finset.sum_comm

variable {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S}
  {c : Machine S T Ω} {D : Events T J}

def through (D : Events T J) (F : Trial T I) (A : Channel T T)
    (B : MatrixMap T T) : MatrixMap T.controlled T.controlled :=
  ∑ j, ((D j).stop.after A (Channel.idChannel T)).map.comp
    ((MatrixMap.kron B (Channel.idChannel (D j).stop.R).map).comp ((D j).path.operation F))

omit [DecidableEq I] in
theorem Routes.process_once (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) (B : Channel T T) :
    (process a c A B).map = through D F A B.map := by
  rw [process_map,d.total F A B ha,through]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← d.unique hn j A B (Channel.idChannel T)]
  rfl

theorem once (D : Events T J) (F : Trial T I) (A : Channel T T)
    (P : Matrix T.controlled I ℂ) :
    UsesOnce (through D F A) P (∑ j, visible ((D j).before F P)) := by
  constructor
  · intro B C
    simp only [through,kron_add,LinearMap.add_comp,LinearMap.comp_add,Finset.sum_add_distrib]
  · intro B hb
    apply Circuit.cp_sum
    intro j
    exact MatrixMap.isCompletelyPositive_comp _ _
      ((D j).stop.after A (Channel.idChannel T)).completelyPositive
      (MatrixMap.isCompletelyPositive_comp _ _
        (MatrixMap.isCompletelyPositive_kron _ _ hb (Channel.idChannel _).completelyPositive)
        (MatrixMap.ofKraus_completelyPositive _))
  · intro u E
    rw [pick_sum]
    ext i i'
    rw [probe_entry,through,LinearMap.sum_apply,Matrix.one_mul,Matrix.trace_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, ((D j).stop.after A (Channel.idChannel T)).tracePreserving,
      LinearMap.comp_apply,reset_trace]
    rw [Route.before,pick_visible,← probe_eq (MatrixMap.ofKraus_completelyPositive _)]
    rfl

end QuantumSwitch.Accuracy.Cut
