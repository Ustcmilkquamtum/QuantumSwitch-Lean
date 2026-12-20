import Paper.Lower.Coherent.Encoding

/-!
# Coordinate formulas for the assembly and window on chronological slices
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {m n : ℕ} {S R : Type} [Fintype R] [DecidableEq R]
    (h : Slices S R m n)

theorem insert_slice (p : Fin (m+1)) (t : Fin (n+1)) (s : S)
    (i j : R) (a : Words (m+1) R) (b : Words (n+1) R) :
    (∑ x, ∑ y, assembly R m (i,a) (p,x) * assembly R n (j,b) (t,y) *
        h p t (s,chrono R p x,chrono R t y)) =
      if a p = i ∧ b t = j then (Fintype.card R : ℂ)⁻¹ *
        h p t (s,a ∘ p.succAbove,b ∘ t.succAbove) else 0 := by
  trans ∑ x, ∑ y,
      (if i = a p ∧ a ∘ p.succAbove = x then Pattern.β R else 0) *
      (if j = b t ∧ b ∘ t.succAbove = y then Pattern.β R else 0) * h p t (s,x,y)
  · refine Fintype.sum_equiv (chrono R p) _ _ fun x => ?_
    refine Fintype.sum_equiv (chrono R t) _ _ fun y => ?_
    simp only [assembly, Matrix.of_apply,arm_entry]
  · by_cases ha : a p = i
    · by_cases hb : b t = j
      · subst i j
        simp [ite_mul,mul_ite,← sq,Pattern.β_square]
      · simp [hb,Ne.symm hb]
    · simp [ha,Ne.symm ha]

theorem insert_entries (s : S) (i j : R) (a : Words (m+1) R) (b : Words (n+1) R) :
    bundle (insertions R m n) (encode h) (s,(i,a),(j,b)) =
      ∑ p, ∑ t, if a p = i ∧ b t = j then (Fintype.card R : ℂ)⁻¹ *
        h p t (s,a ∘ p.succAbove,b ∘ t.succAbove) else 0 := by
  rw [insertions,bundle_entries]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ =>
    insert_slice h p t s i j a b

def cutSlices (k : ℕ) : Slices S R m n :=
  fun p t z => ∑ x, ∑ y,
    Environment.window R m k z.2.1 x * Environment.window R n k z.2.2 y * h p t (z.1,x,y)

theorem cut_entries (k : ℕ) :
    bundle (P R m n k) (encode h) = encode (cutSlices h k) := by
  funext ⟨s,⟨p,a⟩,⟨t,b⟩⟩
  rw [P,bundle_entries]
  simp only [window_eq,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,encode,cutSlices]
  refine Fintype.sum_equiv (chrono R p) _ _ fun x => ?_
  refine Fintype.sum_equiv (chrono R t) _ _ fun y => ?_
  rw [chrono_window,chrono_window]

end

end QuantumSwitch.Paper.Lower.Coherent
