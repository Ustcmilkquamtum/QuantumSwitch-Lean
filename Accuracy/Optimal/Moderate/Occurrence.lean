import Accuracy.Optimal.Moderate.BankTests

/-!
# Each selected site has a unique recorded local decision
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
open scoped Kronecker

namespace Ensemble

variable {k n : ℕ} [NeZero k] {X Y : Register} {M : Machine k n}
  {C : Comb (Wire k) X Y n} {E : Ensemble M C} {D : Fin n → Geometry k}
  {b : Base (Wire k) (Private k) n} {s t : Fin n} {v : State C}

theorem selected_lt (M : Machine k n) (C : Comb (Wire k) X Y n)
    (D : Fin n → Geometry k) (m : ℕ) (a : (run M C D m).Index)
    (e : M.Event) (ht : t ∈ (run M C D m).selected e a) : t.val < m :=
  (mem_chronology t m).mp (scan_selected M C D e _ a t ht)

theorem decision (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    {m : ℕ} (hm : m ≤ n) (a : (run M C D m).Index) (ht : t.val < m) :
    ∃ (z : M.Config) (f : Flag) (r : M.Outcome z t f), ∀ e : M.Event,
      t ∈ (run M C D m).selected e a ↔ e z t f r = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    revert a
    rw [run_succ M C D hm]
    intro a
    dsimp only [advance] at a ⊢
    obtain ⟨i,f,r⟩ := a
    let s : Fin n := ⟨m,hm⟩
    by_cases h : t = s
    · subst t
      refine ⟨(run M C D m).state i,f,r,fun e => ?_⟩
      have hn : s ∉ (run M C D m).selected e i := fun hv =>
        Nat.lt_irrefl m (selected_lt (t := s) M C D m i e hv)
      change s ∈ submit (e _ s f r) s ((run M C D m).selected e i) ↔ _
      cases e ((run M C D m).state i) s f r <;> simp [submit,hn]
    · obtain ⟨z,g,j,hj⟩ := ih (Nat.le_of_succ_le hm) i (by
        have hn : t.val ≠ m := fun he => h (Fin.ext he)
        omega)
      refine ⟨z,g,j,fun e => ?_⟩
      rw [← hj]
      change t ∈ submit (e _ s f r) s ((run M C D m).selected e i) ↔ _
      cases e ((run M C D m).state i) s f r <;> simp [submit,h]

theorem selected_mono (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    {m : ℕ} (hm : m ≤ n) (a : (run M C D m).Index) (e f : M.Event)
    (h : ∀ z t g r, e z t g r = true → f z t g r = true) :
    (run M C D m).selected e a ⊆ (run M C D m).selected f a := by
  intro t ht
  obtain ⟨z,g,r,hg⟩ := decision M C D hm a (selected_lt M C D m a e ht)
  exact (hg f).mpr (h z t g r ((hg e).mp ht))

theorem eligible_disjoint (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    {m : ℕ} (hm : m ≤ n) (a : (run M C D m).Index) :
    Disjoint ((run M C D m).eligible 0 a) ((run M C D m).eligible 1 a) := by
  rw [Finset.disjoint_left]
  intro t ht hs
  unfold eligible at ht hs
  obtain ⟨z,f,r,hf⟩ := decision M C D hm a
    (selected_lt M C D m a (M.tagEvent (true,.inl 0)) ht)
  rw [hf] at ht hs
  simp [Machine.tagEvent] at ht hs
  exact absurd (ht.symm.trans hs) (by simp)

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
