import Paper.Lower.Reverse.Bell

/-!
# Transport through overlapping Bell tests
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {S T G : Type} [DecidableEq S] [DecidableEq T] [Fintype T]
  {i j k : S}

theorem link_sandwich (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : Vec S T G) :
    link i j (link i k (link i j v)) =
      ((Fintype.card T : ℂ)⁻¹ ^ 2) • link i j v := by
  funext ⟨x,g⟩
  rw [link_apply hij, Pi.smul_apply, smul_eq_mul, link_apply hij v]
  split
  · simp only [link_apply hik, update_of_ne hik.symm, update_of_ne hjk.symm,
      update_of_ne hij, update_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [link_apply hij, update_of_ne hik, update_of_ne hjk, update_of_ne hij.symm,
      update_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [update_comm hik, update_comm hjk, update_eq_self, update_comm hij.symm,
      update_idem]
    ring
  · rw [mul_zero]

variable [Fintype S] [Fintype G]

theorem link_transfer (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : Vec S T G} (hv : link i j v = v) :
    weight (link i k v) = (Fintype.card T : ℝ)⁻¹ ^ 2 * weight v := by
  apply (link_projector hij).transfer (link_projector hik) _ hv
  intro w
  simpa using link_sandwich hij hik hjk w

end

end QuantumSwitch.Paper.Lower.Reverse
