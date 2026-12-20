import Accuracy.Allocation.Physical.SuffixStep
import Accuracy.Allocation.Physical.Count

/-! # The reach of a suffix representation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T X Y R : Register}
  {M N : ℕ} {Ω : Finset (Slots M N)}
  {C : Layout I T} {p : ℝ}

abbrev Block (T X Y : Register) {M N : ℕ} (Ω : Finset (Slots M N)) :=
  Circuit (Circuit.homPorts (Slots M N) T) X Y Ω

def active (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (s t : ℝ) :=
  MatrixMap.ofKraus (subKraus C p Z s t)

omit [Nonempty I] in
theorem active_one (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) :
    active C p Z 1 1 = MatrixMap.ofKraus (kraus C p Z) := by
  unfold active
  apply congrArg MatrixMap.ofKraus
  funext i
  cases i <;> simp [subKraus,kraus]

namespace Suffix

structure Represents (C : Layout I T) (p : ℝ) (d : Block T X Y Ω) (F : Suffix I X Y) :
    Prop where
  length : F.Each fun P => P.len = count Ω
  run : ∀ Z s t ρ, process F Z s t ρ =
    d.run (passive (T := T) (active C p Z s t)) ρ
  cancel : ∀ Z, ‖Z‖ ≤ 1/2 → ∀ α β, marked F Z α β = 0

variable {d : Block T X Y Ω} {F : Suffix I X Y}

theorem Represents.sound (h : Represents C p d F) (hp : 0 ≤ p) (hp' : p ≤ 1) : Sound F := by
  refine ⟨?_,h.cancel⟩
  intro Z hz
  have ht : ∀ ρ, (process F Z 1 1 ρ).trace = ρ.trace := by
    intro ρ
    rw [h.run,active_one]
    apply Circuit.run_tp
    rintro (i|i)
    · exact (channel (T := T) _ (normalized C hp hp' hz)).tracePreserving
    · exact (Channel.idChannel T).tracePreserving
  have hu (ρ : CMatrix X) : (totalGram F Z * ρ).trace = ρ.trace := by
    rw [← ht ρ]
    rw [totalGram,process,Ensemble.total,Ensemble.total,Matrix.sum_mul,
      Matrix.trace_sum,Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Tape.gram,Tape.value,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    symm
    rw [Matrix.trace_mul_cycle]
  ext i j
  have he := hu (Matrix.single j i 1)
  rw [Matrix.trace_mul_single] at he
  simpa [Matrix.trace,Matrix.single_apply,Matrix.one_apply,ite_and,eq_comm] using he

omit [Nonempty I] in
theorem Represents.step {Ω : Finset (Slots M N)} {d : Block T (T.tensor R) Y Ω}
    {F : Suffix I (T.tensor R) Y} (h : Represents C p d F)
    (hs : Sound F) (i : Fin M) (hi : .inl i ∉ Ω) :
    Represents C p (.query (.inl i) hi R d) (addCall F C p) := by
  constructor
  · rw [count_call hi]
    exact length_addCall F h.length C p
  · intro Z s t ρ
    rw [addCall,process_both,Circuit.run,LinearMap.comp_apply]
    change process (place F (idle C p ⊗ₖ (1 : CMatrix R)) 1) Z s t ρ +
      process (erasing F C p) Z s t ρ = d.run _
        (MatrixMap.kron (active C p Z s t) (Channel.idChannel R).map ρ)
    rw [process_place,process_erasing,active,active_run,map_add,map_sum]
    simp only [pow_one,h.run,active]
  · exact fun _ hz α β => marked_addCall F hs C p hz α β

end Suffix
end QuantumSwitch.Accuracy.Allocation.Physical
