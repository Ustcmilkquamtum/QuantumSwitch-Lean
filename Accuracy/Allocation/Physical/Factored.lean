import Accuracy.Allocation.Physical.Tracks

/-! # Simultaneous private factorization of the retained amplitudes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register}
  (C : Layout I T) (G : Tracks I T)

def seed (c : Color) (j : (archive G).J) : Retained I ((archive G).m j) :=
  Matrix.of fun p y =>
    bellScale I * (bellScale I * ((G.get j.1).untwisted j.2 p.2
      (Matrix.single (C.F y.1) (C.E c p.1.2) 1) (0,C.F y.2) (0,C.D c p.1.1)))

theorem record_factorized : factorized C (record G) := by
  refine ⟨seed C G,?_⟩
  intro Z _ c j
  obtain ⟨x,y⟩ := j
  ext ⟨α,w⟩ d
  let K := Matrix.single (C.F d.1) (C.E c α.2) (1 : ℂ)
  change bellScale I * (bellScale I * (G.get x).operator Z 1 1 y w K
      (0,C.F d.2) (0,C.D c α.1)) = _
  rw [(G.get x).operator_power]
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single α]
  · simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
      Matrix.one_apply,ite_true,one_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [seed,Matrix.of_apply,K,archive,History.m]
    ring
  · intro β _ hβ
    simp [hβ.symm]
  · simp

end QuantumSwitch.Accuracy.Allocation.Physical
