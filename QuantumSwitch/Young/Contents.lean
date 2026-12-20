import QuantumSwitch.Young.Spectrum

/-!
# Conditions on content sequences

Each entry after the first is one step from an earlier entry. Between
equal entries both neighboring diagonals have to occur. The second
assertion uses the braid relation at distance two.
-/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ} {i j : Fin n}

theorem sign_of_unit {a : ℝ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  exact sq_eq_one_iff.mp h

theorem Weight.predecessor (hx : Weight ρ x) (h : UnitaryRep ρ)
    (hj : 0 < j.val) : ∃ i < j, (x j - x i)^2 = 1 := by
  induction j using WellFoundedLT.induction generalizing x with
  | ind j ih =>
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 = j.val := by dsimp [i]; omega
    by_cases hd : (x j - x i)^2 = 1
    · exact ⟨i,by omega,hd⟩
    have hw := hx.swap hi hd
    by_cases h0 : i.val = 0
    · have h1 := hw.first h0
      rw [Function.comp_apply, swap_apply_left] at h1
      exact (hx.adj_ne h hi ((hx.first h0).trans h1.symm)).elim
    obtain ⟨l,hl,hh⟩ := ih i (by omega) hw (by omega)
    rw [Function.comp_apply, swap_apply_left, Function.comp_apply,
      swap_apply_of_ne_of_ne hl.ne (by omega)] at hh
    exact ⟨l,by omega,hh⟩

theorem Weight.integral (hx : Weight ρ x) (h : UnitaryRep ρ) (j : Fin n) :
    ∃ m : ℤ, (m : ℝ) = x j ∧ |m| ≤ (j.val : ℤ) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h0 : j.val = 0
    · exact ⟨0, by simp [hx.first h0], by simp⟩
    obtain ⟨i,hi,hg⟩ := hx.predecessor h (by omega : 0 < j.val)
    obtain ⟨m,hm,hm'⟩ := ih i hi
    rw [abs_le] at hm'
    rcases sign_of_unit hg with he|he
    · exact ⟨m+1,by push_cast; linarith,abs_le.mpr (by omega)⟩
    · exact ⟨m-1,by push_cast; linarith,abs_le.mpr (by omega)⟩

theorem opposite {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (he : a ≠ b) :
    a = -b := by
  rcases sign_of_unit ha with rfl|rfl <;> rcases sign_of_unit hb with rfl|rfl <;> norm_num at *

set_option maxHeartbeats 600000 in
theorem Weight.between (hx : Weight ρ x) (h : UnitaryRep ρ)
    (hij : i < j) (he : x i = x j) (s : ℝ) (hs : s^2 = 1) :
    ∃ k, i < k ∧ k < j ∧ x k = x i + s := by
  induction hd : j.val - i.val using Nat.strong_induction_on generalizing i j x s with
  | h d ih =>
    have hg : i.val + 1 < j.val := by
      by_contra! hn
      exact hx.adj_ne h (by omega : i.val + 1 = j.val) he
    let a : Fin n := ⟨i.val + 1, by omega⟩
    let b : Fin n := ⟨j.val - 1, by omega⟩
    have ha : i.val + 1 = a.val := rfl
    have hb : b.val + 1 = j.val := by dsimp [b]; omega
    by_cases h₁ : (x a - x i)^2 = 1
    case neg =>
      have hw := hx.swap ha h₁
      have h' : (x ∘ Equiv.swap i a) a = (x ∘ Equiv.swap i a) j := by
        rw [Function.comp_apply, swap_apply_right, Function.comp_apply,
          swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega)]
        exact he
      obtain ⟨k,hk,hk',hke⟩ := ih _ (by omega : j.val - a.val < d) hw
        (by omega : a < j) h' s hs rfl
      rw [Function.comp_apply, swap_apply_of_ne_of_ne (by omega : k ≠ i) hk.ne',
        Function.comp_apply, swap_apply_right] at hke
      exact ⟨k,by omega,hk',hke⟩
    by_cases h₂ : (x j - x b)^2 = 1
    case neg =>
      have hw := hx.swap hb h₂
      have h' : (x ∘ Equiv.swap b j) i = (x ∘ Equiv.swap b j) b := by
        rw [Function.comp_apply, swap_apply_of_ne_of_ne (by omega : i ≠ b) hij.ne,
          Function.comp_apply, swap_apply_left]
        exact he
      obtain ⟨k,hk,hk',hke⟩ := ih _ (by omega : b.val - i.val < d) hw
        (by omega : i < b) h' s hs rfl
      rw [Function.comp_apply, swap_apply_of_ne_of_ne hk'.ne (by omega),
        Function.comp_apply, swap_apply_of_ne_of_ne (by omega : i ≠ b) hij.ne] at hke
      exact ⟨k,hk,by omega,hke⟩
    by_cases h₃ : x a - x i = s
    · exact ⟨a,by omega,by omega,by linarith⟩
    by_cases h₄ : x j - x b = -s
    · exact ⟨b,by omega,by omega,by linarith⟩
    have hu := opposite h₁ hs h₃
    have hv := opposite h₂ (show (-s)^2 = 1 by rw [neg_sq,hs]) h₄
    have hab : a < b := by
      by_contra! hn
      exact hx.no_turn h ha (by omega : a.val + 1 = j.val) h₁ he
    have he' : x a = x b := by linarith
    obtain ⟨k,hk,hk',hke⟩ := ih _ (by omega : b.val - a.val < d) hx hab he' s hs rfl
    have hki : x i = x k := by linarith
    obtain ⟨l,hl,hl',hle⟩ := ih _ (by omega : k.val - i.val < d) hx
      (by omega : i < k) hki s hs rfl
    exact ⟨l,hl,by omega,hle⟩

end QuantumSwitch.Young
