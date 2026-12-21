import Accuracy.Optimal.Moderate.Testing

/-!
# Accounting for two independently selected tests along a history
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

def covered (m : ℕ) (t s : Fin n) (I J : Finset (Fin n)) : Prop :=
  (t.val < m → t ∈ I) ∧ (s.val < m → s ∈ J)

instance (m : ℕ) (t s : Fin n) (I J : Finset (Fin n)) :
    Decidable (covered m t s I J) := by unfold covered; infer_instance

def payment (m : ℕ) (t s : Fin n) : ℝ :=
  (if t.val < m then 4 else 1) * (if s.val < m then 4 else 1)

def multiplier (i t s : Fin n) : ℝ := if t = i ∨ s = i then 4 else 1

theorem payment_nonneg (m : ℕ) (t s : Fin n) : 0 ≤ payment m t s := by
  unfold payment
  split_ifs <;> norm_num

theorem payment_next (i : Fin n) (h : t ≠ s) :
    payment (i.val+1) t s = payment i.val t s * multiplier i t s := by
  unfold payment multiplier
  split_ifs <;> first | norm_num1 <;> done | omega

theorem covered.step {I J : Finset (Fin n)} (h : covered i.val t s I J) {a b : Bool}
    (ht : t = i → a = true) (hs : s = i → b = true) :
    covered (i.val+1) t s (submit a i I) (submit b i J) := by
  have he {u : Fin n} {a : Bool} {I : Finset (Fin n)}
      (h : u.val < i.val → u ∈ I) (ha : u = i → a = true) (hu : u.val < i.val+1) :
      u ∈ submit a i I := by
    by_cases hi : u = i
    · simp [submit,ha hi,hi]
    · have hh := h (by omega)
      cases a <;> simp [submit,hh]
  exact ⟨he h.1 ht,he h.2 hs⟩

theorem selected_sum {F : Type} [Fintype F] {W : F → Type} [∀ j, Fintype (W j)]
    (a : ∀ j, W j → ℝ) (ha : ∀ j r, 0 ≤ a j r)
    (P : ∀ j, W j → Prop) [∀ j, DecidablePred (P j)]
    (f : F) (b : W f → Bool) (hb : ∀ r, b r = true → P f r) :
    (∑ r, if b r then a f r else 0) ≤ ∑ j, ∑ r, if P j r then a j r else 0 := by
  have hn (j : F) (r : W j) : 0 ≤ if P j r then a j r else 0 := by
    split; exacts [ha _ _,le_rfl]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ∑ r, if P j r then a j r else 0)
    (fun j _ => Finset.sum_nonneg (fun r _ => hn j r)) (Finset.mem_univ f))
  exact Finset.sum_le_sum fun r _ => by
    split
    · next h => rw [ite_eq_left (hb _ h)]
    · exact hn _ _

namespace Machine

variable [NeZero k] {M : Machine k n} {z : M.Config} {pick : M.Pick}

theorem charged_step (D : Fin n → Geometry k) (hp : M.Tests pick) (h : t ≠ s)
    (I J : Finset (Fin n)) {u : Batch C (M.Memory z)} (hu : Vacant i u)
    (hr : stageX i ((1 : CMatrix (Fin k)) ⊗ₖ M.support z) u = u) :
    (if covered i.val t s I J then charged D i.val t s u else 0) ≤
      multiplier i t s * ∑ f, ∑ r : M.Outcome z i f,
        if covered (i.val+1) t s (submit (pick 0 z i f r) i I) (submit (pick 1 z i f r) i J)
        then charged D (i.val+1) t s (result C (D i) u ⟨f,r⟩) else 0 := by
  let a := fun f (r : M.Outcome z i f) => charged D (i.val+1) t s (result C (D i) u ⟨f,r⟩)
  have hn : ∀ f r, 0 ≤ a f r := fun _ _ => weight_nonneg _
  let P := fun f (r : M.Outcome z i f) => covered (i.val+1) t s
    (submit (pick 0 z i f r) i I) (submit (pick 1 z i f r) i J)
  by_cases hc : covered i.val t s I J
  · rw [ite_eq_left hc]
    by_cases ht : t = i
    · subst i
      rw [multiplier,ite_eq_left (Or.inl rfl)]
      refine (charged_test D hp hr 0 (prepare_at_t D h u)).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact selected_sum a hn P (true,.inl 0) (pick 0 z t (true,.inl 0))
        (fun _ he => hc.step (fun _ => he) (fun hs => (h hs.symm).elim))
    by_cases hs : s = i
    · subst i
      rw [multiplier,ite_eq_left (Or.inr rfl)]
      refine (charged_test D hp hr 1 (prepare_at_s D h u)).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact selected_sum a hn P (true,.inl 1) (pick 1 z s (true,.inl 1))
        (fun _ he => hc.step (fun ht => (h ht).elim) (fun _ => he))
    rw [multiplier,ite_eq_right (not_or.mpr ⟨ht,hs⟩),one_mul,charged_unmarked D ht hs hu hr]
    exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun r _ => by
      have he : P f r := hc.step (fun e => (ht e).elim) (fun e => (hs e).elim)
      rw [ite_eq_left he]
  · rw [ite_eq_right hc]
    refine mul_nonneg (by unfold multiplier; split <;> norm_num) ?_
    exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun r _ => by
      split; exacts [hn f r,le_rfl]

end Machine


end QuantumSwitch.Accuracy.Optimal.Moderate
