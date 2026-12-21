import Accuracy.Optimal.Moderate.PairLayout

/-! # A spectator relabeling preserves the pair-list row cutoff -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {S T G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
    {n : ℕ} {e : Fin n ↪ S} {p : Perm (S ⊕ S)}

def shiftPair (p : Perm (S ⊕ S)) (x : S → T × T) : S → T × T :=
  fun i => (unpair x (p.symm (.inl i)),unpair x (p.symm (.inr i)))

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem shiftPair_apply (p : Perm (S ⊕ S)) (x : S → T × T) :
    unpair (shiftPair p x) = unpair x ∘ p.symm := by
  funext i
  cases i <;> rfl

variable (hl : ∀ i, p (.inl (e i)) = .inl (e i))
    (hr : ∀ i, p (.inr (e i)) = .inr (e i))
include hl hr

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem shiftPair_in (x : S → T × T) (i : Fin n) : shiftPair p x (e i) = x (e i) := by
  have ha : p.symm (.inl (e i)) = .inl (e i) := p.symm_apply_eq.mpr (hl i).symm
  have hb : p.symm (.inr (e i)) = .inr (e i) := p.symm_apply_eq.mpr (hr i).symm
  simp [shiftPair,ha,hb,unpair]

omit [DecidableEq S] [Fintype T] [DecidableEq T] in
theorem shiftPair_overwrite (x : S → T × T) (y : Words n (T × T)) :
    shiftPair p (overwrite e x y) = overwrite e (shiftPair p x) y := by
  funext a
  by_cases h : ∃ i, e i = a
  · obtain ⟨i,rfl⟩ := h
    rw [shiftPair_in hl hr,overwrite_in,overwrite_in]
  have hh := not_exists.mp h
  rw [overwrite_out e hh]
  have he (z : S ⊕ S) (hz₁ : ∀ i, z ≠ Sum.inl (e i)) (hz₂ : ∀ i, z ≠ Sum.inr (e i)) :
      unpair (overwrite e x y) (p.symm z) = unpair x (p.symm z) := by
    have h₁ (i : Fin n) : p.symm z ≠ .inl (e i) :=
      fun h' => hz₁ i ((p.symm_apply_eq.mp h').trans (hl i))
    have h₂ (i : Fin n) : p.symm z ≠ .inr (e i) :=
      fun h' => hz₂ i ((p.symm_apply_eq.mp h').trans (hr i))
    cases h' : p.symm z with
    | inl b =>
      have hb (i : Fin n) : e i ≠ b := fun hi =>
        h₁ i (h'.trans (congrArg _ hi.symm))
      simp [unpair,overwrite_out e hb]
    | inr b =>
      have hb (i : Fin n) : e i ≠ b := fun hi =>
        h₂ i (h'.trans (congrArg _ hi.symm))
      simp [unpair,overwrite_out e hb]
  unfold shiftPair
  exact Prod.ext (he _ (fun i h' => hh i (Sum.inl.inj h').symm) (fun _ => by simp))
    (he _ (fun _ => by simp) (fun i h' => hh i (Sum.inr.inj h').symm))

omit [DecidableEq S] in
theorem row_shift_apply (h : ℕ) (v : Vec (S ⊕ S) T G) (x : S → T × T) (g : G) :
    row e h (group p v) (x,g) = row e h (group 1 v) (shiftPair p x,g) := by
  have ha : shiftPair p x ∘ e = x ∘ e := funext (shiftPair_in hl hr x)
  simp only [row,Block.act_apply,ports,group_apply,ha,
    ← shiftPair_overwrite hl hr,shiftPair_apply]
  rfl

omit [DecidableEq S] in
theorem row_shift {h : ℕ} {v : Vec (S ⊕ S) T G}
    (hv : row e h (group 1 v) = group 1 v) :
    row e h (group p v) = group p v := by
  funext ⟨x,g⟩
  rw [row_shift_apply hl hr,hv,group_apply,group_apply,shiftPair_apply]
  rfl

theorem row_shift_loss [Fintype S] [Fintype G] (h : ℕ) (v : Vec (S ⊕ S) T G) :
    weight (group p v - row e h (group p v)) =
      weight (group 1 v - row e h (group 1 v)) := by
  let f := (pairLayout (G := G) (T := T) p).trans (pairLayout 1).symm
  let w := group 1 v - row e h (group 1 v)
  have he : group p v - row e h (group p v) = w ∘ f := by
    funext ⟨x,g⟩
    change group p v (x,g) - row e h (group p v) (x,g) =
      group 1 v (shiftPair p x,g) - row e h (group 1 v) (shiftPair p x,g)
    rw [row_shift_apply hl hr,group_apply,group_apply,shiftPair_apply]
    rfl
  rw [he]
  exact Equiv.sum_comp f (fun z => ‖w z‖^2)

end QuantumSwitch.Accuracy.Optimal.Moderate
