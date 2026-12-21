import Accuracy.Optimal.Moderate.TestAdjoint

/-! # Testing and differentiating the purified vectors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {U : Pair k → Flow M C}

variable {J X Y : Finset (Fin n)} {V : Fin n → Pair k → Flow M C}

def probe (C : Protocol k n) (X Y : Finset (Fin n)) (q : Pair k) :
    State C →ₗ[ℂ] (T.final C).Slice where
  toFun v := T.bothEnds X Y q (Flow.base M v) (T.final C)
  map_add' u v := by
    apply Flow.at_ext
    intro F
    rw [overlap_add_right,T.both_adjoint,T.both_adjoint,T.both_adjoint]
    change overlap _ (purify M C T.D (u+v)) = _
    rw [map_add,overlap_add_right]
    rfl
  map_smul' a u := by
    apply Flow.at_ext
    intro F
    rw [RingHom.id_apply, overlap_smul_right,T.both_adjoint,T.both_adjoint]
    change overlap _ (purify M C T.D (a • u)) = _
    rw [map_smul,overlap_smul_right]
    rfl

theorem probe_adjoint (X Y : Finset (Fin n)) (q : Pair k) (u v : State C) :
    overlap (purify M C T.D u) (T.probe C X Y q v) =
      overlap (T.probe C X Y q.swap u) (purify M C T.D v) :=
  T.both_adjoint X Y q (Flow.base M u) (Flow.base M v)

theorem probe_trace (X Y : Finset (Fin n)) (u : State C) :
    ∑ i, T.probe C X Y (i,i) u = 0 := by
  have h := congrFun (T.both_trace X Y (Flow.base M u)) (T.final C)
  rw [Finset.sum_apply] at h
  exact h

theorem probe_center (X Y : Finset (Fin n)) (U : Pair k → State C) :
    ∑ l, T.probe C X Y l (∑ r, traceless k r l • U r) = ∑ l, T.probe C X Y l (U l) := by
  simp only [traceless_apply,map_sub,map_smul,Finset.sum_sub_distrib]
  suffices (∑ l, trUnit l • (T.probe C X Y l) (∑ i, U (i,i))) = 0 by rw [this,sub_zero]
  simp only [Fintype.sum_prod_type,trUnit,ite_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Finset.smul_sum,T.probe_trace,smul_zero]

def evaluateD (X Y : Finset (Fin n)) (U : Pair k → State C) : (T.final C).Slice :=
  ∑ q, T.probe C X Y q (U q)

theorem evaluateD_eq (X Y : Finset (Fin n)) (C : Protocol k n) (b j c d : Bit) :
    T.evaluateD X Y (fun q => ∑ r ∈ Y, T.varied C b j c d r q) =
      T.testD X Y (T.response C b j c d) (T.final C) := by
  simp only [evaluateD,testD,map_sum,Finset.sum_apply]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← T.probe_center]
  simp only [response,bent_eq]
  rfl

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
