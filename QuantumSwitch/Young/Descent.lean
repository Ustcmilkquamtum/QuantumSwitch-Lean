import QuantumSwitch.Young.Gather
import QuantumSwitch.Young.Neighbours
import QuantumSwitch.Young.Branch

/-!
# Detecting identities on a single predecessor

Inside a given sector, the invariant span of the paths ending in any
specified removable corner contains the whole sector.
-/

open Matrix Equiv
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {μ ν : YoungDiagram} {p : ℕ × ℕ} {n : ℕ}

theorem template_exists (μ : YoungDiagram) :
    ∃ f : ℕ → ℕ × ℕ, Template μ f μ.card ∧ ∀ p ∈ μ, ∃ i < μ.card, f i = p := by
  generalize hn : μ.card = n
  induction n generalizing μ with
  | zero =>
    refine ⟨fun _ => (0,0), ⟨by simp,by simp,by simp⟩,?_⟩
    intro p hp
    have : 0 < μ.card := Finset.card_pos.mpr ⟨_,hp⟩
    omega
  | succ n ih =>
    obtain ⟨i,hi⟩ := exists_down (by omega : 0 < μ.card)
    let ν := shrink μ i
    let q := (i,μ.rowLen i - 1)
    have he : Adds ν μ q := add_shrink hi
    have hn' : ν.card = n := Nat.succ.inj (he.size.symm.trans hn)
    obtain ⟨f,hf,hp⟩ := ih ν hn'
    let g := fun t => if t = n then q else f t
    have hg (t) (ht : t < n) : g t = f t := ite_eq_right ht.ne
    have hq : g n = q := ite_eq_left rfl
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl|hl
      · rw [hq]; exact he.cell
      rw [hg t hl]
      exact he.le (hf.mem t hl)
    · intro s t hst ht
      have hs : s < n := by omega
      rw [hg s hs]
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl|hl
      · rw [hq]
        exact fun e => he.1 (e ▸ hf.mem s hs)
      rw [hg t hl]
      exact hf.inj s t hst hl
    · intro t ht p hl
      rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with rfl|hlt
      · rw [hq] at hl
        have hpm : p ∈ μ.cells := μ.isLowerSet hl.le he.cell
        rw [he.2, Finset.mem_insert] at hpm
        obtain ⟨s,hs,hsp⟩ := hp p (hpm.resolve_left hl.ne)
        exact ⟨s,hs,(hg s hs).trans hsp⟩
      rw [hg t hlt] at hl
      obtain ⟨s,hs,hsp⟩ := hf.down t hlt p hl
      exact ⟨s,hs,(hg s (hs.trans hlt)).trans hsp⟩
    · intro p hp'
      rw [← YoungDiagram.mem_cells, he.2, Finset.mem_insert] at hp'
      rcases hp' with rfl|hm
      · exact ⟨n,by omega,hq⟩
      obtain ⟨s,hs,hsp⟩ := hp p hm
      exact ⟨s,by omega,(hg s hs).trans hsp⟩

theorem Begins.trim_shape {x : Fin (n+1) → ℝ} {f : ℕ → ℕ × ℕ}
    (h : Admissible (word (Young.trim x))) (hf : Template μ f n)
    (hp : Begins (word x) f n) (hn : μ.card = n) :
    diagram (Young.trim x) = μ := by
  rw [diagram, shapeOf_eq h]
  apply YoungDiagram.ext
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq (hn.trans h.shape_size.symm))
  rw [h.shape_cells]
  intro p hm
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  have he : cell (word (Young.trim x)) i = cell (word x) i.castSucc := by
    unfold cell index
    simp only [word, Young.trim,Fin.val_castSucc]
    suffices ∀ a : ℤ, count (word (Young.trim x)) i.val a =
        count (word x) i.val a by rw [this]
    intro a
    have he : occurrences (word x) i.val a =
        (occurrences (word (Young.trim x)) i.val a).image Fin.castSucc := by
      ext k
      induction k using Fin.lastCases with
      | last =>
        rw [Finset.mem_image,mem_occurrences]
        exact iff_of_false (by simp)
          (by rintro ⟨j,_,hj⟩; exact j.castSucc_lt_last.ne hj)
      | cast j => simp [mem_occurrences,word,Young.trim]
    rw [count,count,he, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
  rw [he,hp _ i.isLt]
  exact hf.mem _ i.isLt

variable {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin (n+1)) →* Matrix E E ℂ}

theorem descend (h : UnitaryRep ρ) (hn : μ.card = n) (ha : Adds μ ν p)
    {A : Matrix E E ℂ} (hc : ∀ g, Commute A (ρ g))
    (hz : A * sector h ν * sector h.subgroup μ = 0) :
    A * sector h ν = 0 := by
  let U := LinearMap.ker (Matrix.mulVecLin A)
  have hu : Invariant ρ U := by
    intro g v hv
    change A *ᵥ v = 0 at hv
    change A *ᵥ (ρ g *ᵥ v) = 0
    rw [mulVec_mulVec, (hc g).eq, ← mulVec_mulVec, hv, mulVec_zero]
  obtain ⟨f,hf,_⟩ := template_exists μ
  rw [hn] at hf
  have hg : Template ν f n := ⟨fun t ht => ha.le (hf.mem t ht),hf.inj,hf.down⟩
  have ht : Contains ρ U ν f n := by
    intro x v hv e hd hp
    have hx : Weight ρ x := ⟨v,hv,e⟩
    have hd' := hp.trim_shape (hx.trim.admissible h.subgroup) hf hn
    have hv' := congrArg (fun B : Matrix E E ℂ => B *ᵥ v) hz
    change A *ᵥ v = 0
    simpa only [← mulVec_mulVec,sector_apply _ _ e.trim,hd',ite_true,sector_apply _ _ e,
      hd,zero_mulVec] using hv'
  apply ext_joint h
  intro x v hv e
  rw [← mulVec_mulVec,sector_apply _ _ e,zero_mulVec]
  split
  · exact gather h hu hg ht e hv (by assumption)
  exact mulVec_zero _

end QuantumSwitch.Young
