import QuantumSwitch.Young.Sectors

/-!
# Reordering paths inside one shape

The proof works in any invariant subspace. An adjacent move is invertible
precisely when the two contents do not differ by one in absolute value.
Any prescribed initial sequence of boxes closed under predecessors can
be moved to the front.
-/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {z : Fin n → ℤ} {i j : Fin n}

theorem Admissible.order (hz : Admissible z) (h : cell z i ≤ cell z j) : i ≤ j := by
  obtain ⟨k,hk,he⟩ := hz.down h
  rwa [← cell_injective z he]

theorem Admissible.incomparable (hz : Admissible z) (hij : i < j)
    (h : ¬cell z i ≤ cell z j) : z j - z i ≠ 1 ∧ z j - z i ≠ -1 := by
  have hn : ¬cell z j ≤ cell z i := fun e => hij.not_ge (hz.order e)
  have hi := content_cell z i
  have hj := content_cell z j
  rw [Prod.le_def] at hn h
  unfold content at hi hj
  omega

theorem cell_before (z : Fin n → ℤ) {l : Fin n} (hli : l < i) (hlj : l < j) :
    cell (z ∘ swap i j) l = cell z l := by
  have he (a : ℤ) : occurrences (z ∘ swap i j) l.val a = occurrences z l.val a := by
    ext k
    rw [mem_occurrences, mem_occurrences]
    by_cases hk : k.val < l.val
    · rw [Function.comp_apply, swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [hk]
  simp only [cell, index, count, he, Function.comp_apply, swap_apply_of_ne_of_ne hli.ne hlj.ne]

theorem cell_adjacent_left (z : Fin n → ℤ) (hij : i.val + 1 = j.val)
    (h : z i ≠ z j) : cell (z ∘ swap i j) i = cell z j := by
  have he : occurrences (z ∘ swap i j) i.val (z j) = occurrences z j.val (z j) := by
    ext k
    rw [mem_occurrences, mem_occurrences]
    by_cases hk : k.val < i.val
    · rw [Function.comp_apply, swap_apply_of_ne_of_ne (by omega) (by omega)]
      have hk' : k.val < j.val := by omega
      simp [hk,hk']
    by_cases hki : k = i
    · subst k; simp [h]
    have hk' : ¬ k.val < j.val := by omega
    simp [hk,hk']
  simp only [cell, index, count, Function.comp_apply, swap_apply_left, he]

variable {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ} {v : E → ℂ}
  {U : Submodule ℂ (E → ℂ)} {μ : YoungDiagram}

def Invariant (ρ : Perm (Fin n) →* Matrix E E ℂ) (U : Submodule ℂ (E → ℂ)) : Prop :=
  ∀ g v, v ∈ U → ρ g *ᵥ v ∈ U

omit [Fintype E] [DecidableEq E] in
theorem real_smul_mem {w : E → ℂ} (r : ℝ) (hw : w ∈ U) : r • w ∈ U := by
  have he : r • w = (r : ℂ) • w := by ext; simp [Complex.real_smul]
  rw [he]
  exact U.smul_mem _ hw

theorem Invariant.from_interchange (hu : Invariant ρ U) (i j : Fin n)
    (d : ℝ) (hd : d^2 ≠ 1) (hw : d • (S ρ i j *ᵥ v) - v ∈ U) : v ∈ U := by
  have hs : S ρ i j *ᵥ (d • (S ρ i j *ᵥ v) - v) ∈ U := hu _ _ hw
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, S_sq, one_mulVec] at hs
  have he := U.add_mem (real_smul_mem d hs) hw
  rw [smul_sub] at he
  have he' : (d ^ 2 - 1) • v ∈ U := by
    rw [sub_smul, one_smul, pow_two, mul_smul]
    simpa only [sub_add_sub_cancel] using he
  have hh := real_smul_mem (d^2 - 1)⁻¹ he'
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hd), one_smul] at hh
  exact hh

/-- Predecessors of each specified box already occur in the prefix. -/
structure Template (μ : YoungDiagram) (f : ℕ → ℕ × ℕ) (k : ℕ) : Prop where
  mem : ∀ t < k, f t ∈ μ
  inj : ∀ s t, s < t → t < k → f s ≠ f t
  down : ∀ t < k, ∀ p, p < f t → ∃ s < t, f s = p

def Begins (z : Fin n → ℤ) (f : ℕ → ℕ × ℕ) (m : ℕ) : Prop :=
  ∀ i : Fin n, i.val < m → cell z i = f i.val

variable {f : ℕ → ℕ × ℕ} {m k : ℕ}

theorem Begins.incomp (hf : Template μ f k) (hm : m < k)
    (hp : Begins z f m) (hj : cell z j = f m) (hi : m ≤ i.val) (hij : i < j) :
    ¬cell z i ≤ cell z j := by
  intro he
  have hl := lt_of_le_of_ne he (fun h => hij.ne (cell_injective z h))
  rw [hj] at hl
  obtain ⟨s,hs,hs'⟩ := hf.down m hm _ hl
  let l : Fin n := ⟨s,by omega⟩
  have he' : cell z l = cell z i := (hp l hs).trans hs'
  have ht := cell_injective z he'
  have : i.val = s := congrArg Fin.val ht.symm
  omega

end QuantumSwitch.Young
