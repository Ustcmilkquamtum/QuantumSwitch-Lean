import QuantumSwitch.Young.Reorder

/-! # Pulling a prescribed initial subtableau to the front -/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ} {v : E → ℂ}
  {U : Submodule ℂ (E → ℂ)} {μ : YoungDiagram}
  {f : ℕ → ℕ × ℕ} {m k : ℕ}

def Contains (ρ : Perm (Fin n) →* Matrix E E ℂ) (U : Submodule ℂ (E → ℂ))
    (μ : YoungDiagram) (f : ℕ → ℕ × ℕ) (m : ℕ) : Prop :=
  ∀ (x : Fin n → ℝ) (v : E → ℂ), v ≠ 0 → Joint ρ x v → diagram x = μ →
    Begins (word x) f m → v ∈ U

set_option maxHeartbeats 650000 in
theorem Contains.step (h : UnitaryRep ρ) (hu : Invariant ρ U) (hf : Template μ f k)
    (hm : m < k) (hc : Contains ρ U μ f (m+1)) : Contains ρ U μ f m := by
  intro x v hv e hd hp
  have hx : Weight ρ x := ⟨v,hv,e⟩
  have hj : f m ∈ (hx.admissible h).shape := by rw [← hx.diagram_eq h, hd]; exact hf.mem m hm
  rw [← YoungDiagram.mem_cells, (hx.admissible h).shape_cells, Finset.mem_image] at hj
  obtain ⟨j,_,hj⟩ := hj
  clear hx
  induction j using WellFoundedLT.induction generalizing x v with
  | ind j ih =>
    have hmj : m ≤ j.val := by
      by_contra! he
      exact hf.inj _ _ he hm ((hp j he).symm.trans hj)
    by_cases hje : j.val = m
    · apply hc x v hv e hd
      intro i hi
      by_cases hle : i.val < m
      · exact hp i hle
      have : i = j := by omega
      rw [this, hj, hje]
    let i : Fin n := ⟨j.val - 1,by omega⟩
    have hij : i.val + 1 = j.val := by dsimp [i]; omega
    have hl : i < j := by omega
    have hx : Weight ρ x := ⟨v,hv,e⟩
    have hi := (hx.admissible h).incomparable hl
      (hp.incomp hf hm hj (by omega : m ≤ i.val) hl)
    have hg : (x j - x i)^2 ≠ 1 := by
      rw [← hx.cast_word h i, ← hx.cast_word h j]
      have : (word x j - word x i)^2 ≠ 1 := fun a => (sq_eq_one_iff.mp a).elim hi.1 hi.2
      exact_mod_cast this
    apply hu.from_interchange i j (x j - x i) hg
    let w := (x j - x i) • (S ρ i j *ᵥ v) - v
    by_cases hw : w = 0
    · change w ∈ U
      rw [hw]
      exact U.zero_mem
    have e' := e.interchange hij
    have hw' : Weight ρ (x ∘ swap i j) := ⟨w,hw,e'⟩
    have hd' := (hx.permuted h hw').trans hd
    have hp' : Begins (word (x ∘ swap i j)) f m := by
      intro l hl'
      exact (cell_before (word x) (by omega : l < i) (by omega : l < j)).trans (hp l hl')
    have hne : word x i ≠ word x j :=
      fun he => hx.adj_ne h hij (by rw [← hx.cast_word h i, ← hx.cast_word h j, he])
    have hi' := (cell_adjacent_left (word x) hij hne).trans hj
    exact ih i hl (x ∘ swap i j) w hw e' hd' hp' (Finset.mem_univ i) hi'

theorem gather (h : UnitaryRep ρ) (hu : Invariant ρ U) (hf : Template μ f k)
    (hc : Contains ρ U μ f k) (e : Joint ρ x v) (hv : v ≠ 0)
    (hd : diagram x = μ) : v ∈ U := by
  have hb (r : ℕ) : Contains ρ U μ f (k-r) := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
      by_cases hr : r < k
      · apply Contains.step h hu hf (by omega)
        rwa [show (k - (r + 1)) + 1 = k - r by omega]
      rwa [show k - (r+1) = k - r by omega]
  have ht := hb k
  rw [Nat.sub_self] at ht
  exact ht x v hv e hd (by intro i hi; omega)

end QuantumSwitch.Young
