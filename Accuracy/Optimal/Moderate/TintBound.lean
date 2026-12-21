import Accuracy.Optimal.Moderate.UnitEdit

/-! # One-coordinate variations of a directional first-row estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

open Gaussian
open scoped MatrixOrder ComplexOrder

variable [Fintype A] [DecidableEq A] {w : Fin k → ℂ}

theorem tint_bound (t : Fin n) (hw : lengthSq w ≤ 1) (U : Batch C A) :
    weight (insideX t (tint w) U) ≤ 2 * weight U := by
  have he : boost w (1/8) ≤ (2 : ℝ) • (1 : CMatrix (Fin k)) := by
    have hg := equal_split_gain
    rw [boost,show (2 : ℝ) = 1+1 by norm_num,add_smul,one_smul]
    exact add_le_add le_rfl ((smul_le_of_le_one_left (ray_nonneg w) (by linarith only [hg])).trans
      (ray_le_one hw))
  have h := stageX_mono t (kron_left_mono he (zero_le_one : 0 ≤ (1 : CMatrix A))) U
  have hh := tint_energy true t t (1 : CMatrix A) w U
  simp only [ite_true,energy,one_kronecker_one,stageX_one,overlap_self,Complex.ofReal_re] at hh
  have hx := energy_scalar t 2 U
  rw [energy,kronecker_smul] at hx
  rw [smul_kronecker] at h
  exact hh.le.trans (h.trans_eq hx)

theorem cell_contraction {S G T : Type} [Fintype S] [DecidableEq S] [Fintype G]
    [Fintype T] [DecidableEq T] (i : S) (a b : T) (v : Vec S T G) :
    weight (cell i a b v) ≤ weight v := by
  have hp : Projector (cell (G := G) i b b) :=
    ⟨cell_adjoint _ _ _,fun u => (cell_mul _ _ _ _ _ _).trans (ite_eq_left rfl)⟩
  have h := cell_adjoint i b a v (cell i a b v)
  rw [cell_mul,ite_eq_left rfl,hp.expectation,overlap_self] at h
  exact (Complex.ofReal_injective h).symm.le.trans (hp.bound v)

theorem unitEdit_weight (j : Site n) (q : Pair k) (U : Batch C A) :
    weight (unitEdit C j q A U) ≤ weight U := by
  have h := cell_contraction j q.1 q.2 (wire C A U)
  rw [← unit_wire] at h
  exact (wave_weight _ _).symm.le.trans (h.trans_eq (wave_weight _ _))

theorem paint_unit {I : Finset (Fin n)} {j : Site n} (hj : ∀ t ∈ I, stored t ≠ j)
    (P : CMatrix (Fin k)) (q : Pair k) (U : Batch C A) :
    paint I P (unitEdit C j q A U) = unitEdit C j q A (paint I P U) := by
  apply (wire C A).injective
  rw [paint_wire,unit_wire,unit_wire,paint_wire]
  exact ports_cell _ (fun i => hj _ (inside_mem I i)) _ _ _ _

theorem paint_unit_le (I : Finset (Fin n)) (hw : lengthSq w ≤ 1) (j : Site n)
    (q : Pair k) (U : Batch C A) :
    weight (paint I (tint w) (unitEdit C j q A U)) ≤ 2 * weight (paint I (tint w) U) := by
  by_cases he : ∃ t ∈ I, stored t = j
  · obtain ⟨t,ht,rfl⟩ := he
    have hn : ∀ u ∈ I.erase t, stored u ≠ stored t := by
      intro u hu
      simp [stored,(Finset.mem_erase.mp hu).1]
    have h := tint_bound t hw (paint (I.erase t) (tint w) (unitEdit C (stored t) q A U))
    rw [← paint_insert (Finset.notMem_erase t I),Finset.insert_erase ht,paint_unit hn] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((unitEdit_weight _ _ _).trans
      (paint_mono (Finset.erase_subset t I) _ _)) (by norm_num))
  · rw [paint_unit (fun t ht h => he ⟨t,ht,h⟩)]
    exact (unitEdit_weight _ _ _).trans
      (le_mul_of_one_le_left (weight_nonneg _) (by norm_num))

end QuantumSwitch.Accuracy.Optimal.Moderate
