import Paper.Lower.Reverse.Units
import Paper.Lower.Reverse.Fresh

/-!
# The retained halves have a joint product maximally mixed marginal
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {m n : ℕ} {T X L : Register} {c : Comb T X (L.tensor T) n}
  {b : Base T (T × T) n} {v : Output c}

theorem unitOp_before (p : Fin n) (hv : v ∈ slice c (b.before p.val))
    (e : Fin m ↪o Fin n) (he : ∀ i, e i < p) (a d : Words m T) :
    unitOp e a d v ∈ slice c (b.before p.val) := by
  induction m with
  | zero => rw [unitOp_zero]; exact hv
  | succ m ih =>
    rw [unitOp_next]
    exact half_before _ _ (he _) (ih (init e) (fun i => he i.castSucc) _ _)

theorem unit_marginal (hv : v ∈ slice c (b.before 0)) (e : Fin m ↪o Fin n)
    (he : ∀ i, b.family (e i) = replaced T) (a d : Words m T) :
    overlap v (unitOp e a d v) =
      if a = d then (Fintype.card T : ℂ)⁻¹ ^ m * overlap v v else 0 := by
  induction m with
  | zero =>
    rw [unitOp_zero, ite_eq_left (Subsingleton.elim _ _), pow_zero, one_mul]
  | succ m ih =>
    let p := e (Fin.last m)
    have hb : v ∈ slice c (b.before p.val) :=
      slice_mono (fun _ h j _ => h j (Nat.zero_le _)) hv
    have h₀ : slice c (b.before p.val) ≤ slice c (released b p) := slice_released (he _)
    have hh : ∀ j, init e j < p := fun j => e.strictMono j.castSucc_lt_last
    have hu := h₀ (unitOp_before p hb (init e) hh (a ∘ Fin.castSucc) (d ∘ Fin.castSucc))
    rw [unitOp_next, fresh_cell _ _ (h₀ hb) hu,
      ih (init e) (fun j => he j.castSucc)]
    simp only [words_eq (m := m), ite_and, pow_succ']
    split_ifs <;> ring

theorem by_units (e : Fin m ↪o Fin n) (M : CMatrix (Words m T)) (v : Output c) :
    (ports (halves e)).act M v = ∑ a, ∑ d, M a d • unitOp e a d v := by
  funext ⟨x,g⟩
  simp [Block.act_apply, ports, Finset.sum_apply, unitOp_apply, mul_ite]

theorem product_marginal (hv : v ∈ slice c (b.before 0)) (e : Fin m ↪o Fin n)
    (he : ∀ i, b.family (e i) = replaced T) (M : CMatrix (Words m T)) :
    overlap v ((ports (halves e)).act M v) =
      M.trace * ((Fintype.card T : ℂ)⁻¹ ^ m * (weight v : ℂ)) := by
  rw [by_units e M v]
  simp [overlap_sum_right, overlap_smul_right, unit_marginal hv e he, overlap_self,
    Matrix.trace, Finset.sum_mul]

end

end QuantumSwitch.Paper.Lower.Reverse
