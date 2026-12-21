import Accuracy.Lower.Frame.Rows
import Accuracy.Lower.Frame.Types

/-! # Coherent input and local bounds for derivative rows -/

open Matrix QIT Function
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Dark
open Lower Lower.Frame

variable {T X Y : Register} {n : ℕ} {E R : Type} [Fintype E] [Fintype R] [DecidableEq R]
  (C : Comb T X Y n) (v : X × R → ℂ) (b : Base T E n)

def run (A : Family T E n) : Space C E R → ℂ :=
  ∑ p : X × R, v p • atom C A p.2 p.1

theorem run_weight : weight (run C v b.family) = weight v := by
  unfold run
  rw [weight_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight_scale]
    have he := atom_pair C b.family b.family i.2 i.2 i.1 i.1
    rw [overlap_self,gram_one C _ _ b.iso] at he
    apply_fun Complex.re at he
    simp at he
    rw [he,mul_one]
  · intro i _ j _ hij
    rw [overlap_smul_left,overlap_smul_right,atom_pair,gram_one C _ _ b.iso,
      Matrix.one_apply]
    split_ifs <;> simp
    grind

theorem run_replace {A : Family T E n} (s : Fin n) (F : E → CMatrix T)
    (h : b.before s.val A) :
    (run C v (update A s F), run C v A) ∈ replacement C R b s F := by
  rw [run,run,pair_sum]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ (v p) (replacement_atom h p.2 p.1 F)

variable [Nonempty E] {k : ℕ} {u w : Pair k → Space C E R → ℂ}
  {s : Fin n} {F : Pair k → E → CMatrix T} {a : ℝ}
  {C b}

theorem single_estimate (hF : Bound a (rowTable F))
    (h : ∀ l, (u l, w l) ∈ replacement C R b s (F l)) (m : Pair k) :
    weight (u m) ≤ a * weight (w m) := by
  have he := row_estimate (u := fun l => if l = m then u l else 0)
    (v := fun l => if l = m then w l else 0) (C := C) (R := R) (s := s) (b := b)
    hF (by
      intro l
      split
      · exact h l
      · exact Submodule.zero_mem _)
  simpa [apply_ite weight] using he

theorem diagonal_estimate (hF : Bound a (rowTable F))
    {w : Space C E R → ℂ}
    (h : ∀ l, (u l, w) ∈ replacement C R b s (F l)) :
    weight (∑ j, u (j,j)) ≤ a * (k * weight w) := by
  have he := row_estimate (u := fun l => if l.1 = l.2 then u l else 0)
    (v := fun l => if l.1 = l.2 then w else 0) (C := C) (R := R) (s := s) (b := b)
    hF (by
      intro l
      split
      · exact h l
      · exact Submodule.zero_mem _)
  simpa [Fintype.sum_prod_type,apply_ite weight] using he

end QuantumSwitch.Accuracy.Optimal.Shared.Dark
