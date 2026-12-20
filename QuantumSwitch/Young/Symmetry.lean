import QuantumSwitch.Young.Gather

/-! # Long rows and columns force a symmetric or alternating subset -/

open Equiv Matrix
noncomputable section
namespace QuantumSwitch.Young

variable {n k : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ} {v : E → ℂ}
  {s : Finset (Fin n)} {a : ℝ} {μ : YoungDiagram}

def SymmetricOn (ρ : Perm (Fin n) →* Matrix E E ℂ) (a : ℝ)
    (s : Finset (Fin n)) (v : E → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → S ρ i j *ᵥ v = a • v

def symmetrySpan (ρ : Perm (Fin n) →* Matrix E E ℂ) (a : ℝ) (k : ℕ) :=
  Submodule.span ℂ {v : E → ℂ | ∃ s : Finset (Fin n), s.card = k ∧ SymmetricOn ρ a s v}

theorem SymmetricOn.map (h : SymmetricOn ρ a s v) (g : Perm (Fin n)) :
    SymmetricOn ρ a (s.image g) (ρ g *ᵥ v) := by
  intro i hi j hj hij
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hj
  rw [mulVec_mulVec, ← perm_S, ← mulVec_mulVec, h l hl r hr (ne_of_apply_ne g hij),
    mulVec_smul]

theorem symmetrySpan_invariant (ρ : Perm (Fin n) →* Matrix E E ℂ) (a : ℝ) (k : ℕ) :
    Invariant ρ (symmetrySpan ρ a k) := by
  intro g v hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,he⟩ := hw
    exact Submodule.subset_span ⟨s.image g,
      (Finset.card_image_of_injective _ g.injective).trans hs,he.map g⟩
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul b x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ b hx

theorem of_adjacent_symmetry (ha : a^2 = 1)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → j.val < k → S ρ i j *ᵥ v = a • v) :
    SymmetricOn ρ a (Finset.univ.filter (fun i : Fin n => i.val < k)) v := by
  have hs (i j : Fin n) (hi : i < j) (hj : j.val < k) : S ρ i j *ᵥ v = a • v := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases he : i.val + 1 = j.val
      · exact h i j he hj
      let l : Fin n := ⟨j.val-1,by omega⟩
      have hl : l.val + 1 = j.val := by dsimp [l]; omega
      have h₁ := h l j hl hj
      have h₂ := ih l (by omega) (by omega) (by omega)
      have ht : S ρ i j = S ρ l j * S ρ i l * S ρ l j := by
        unfold S
        rw [← map_mul, ← map_mul, swap_mul_swap_mul_swap (by omega : i ≠ l) hi.ne, swap_comm]
      rw [ht, ← mulVec_mulVec, ← mulVec_mulVec, h₁, mulVec_smul, h₂, mulVec_smul,
        mulVec_smul, h₁, smul_smul, ← pow_two, ha, one_smul]
  intro i hi j hj he
  rcases he.lt_or_gt with hl|hl
  · exact hs i j hl (Finset.mem_filter.mp hj).2
  · rw [S_comm]; exact hs j i hl (Finset.mem_filter.mp hi).2

theorem first_card (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
  rcases hk.eq_or_lt with rfl|hlt
  · simp
  have hs : (Finset.univ.filter fun i : Fin n => i.val < k) = Finset.Iio (⟨k,hlt⟩ : Fin n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rfl
  rw [hs, Fin.card_Iio]

theorem symmetry_of_template (h : UnitaryRep ρ) (e : Joint ρ x v) (hv : v ≠ 0)
    {f : ℕ → ℕ × ℕ} (hk : k ≤ n) (hf : Template (diagram x) f k)
    (ha : a^2 = 1) (hs : ∀ l, l + 1 < k →
      (content (f (l+1)) : ℝ) - (content (f l) : ℝ) = a) :
    v ∈ symmetrySpan ρ a k := by
  refine gather h (symmetrySpan_invariant _ _ _) hf ?_ e hv rfl
  intro y w hw e' _ hb
  have hy : Weight ρ y := ⟨w,hw,e'⟩
  refine Submodule.subset_span ⟨_,first_card hk,of_adjacent_symmetry ha ?_⟩
  intro i j hij hj
  have he : y j - y i = a := by
    have he := hs i.val (by omega)
    rw [hij, ← hb j hj, ← hb i (by omega), content_cell, content_cell,
      hy.cast_word h, hy.cast_word h] at he
    exact he
  rw [e'.unit h hij (by rw [he,ha]), he]

theorem row_template (hk : k ≤ μ.rowLen 0) : Template μ (fun i => (0,i)) k where
  mem _ ht := YoungDiagram.mem_iff_lt_rowLen.mpr (ht.trans_le hk)
  inj s t hst _ := fun he => hst.ne (congrArg Prod.snd he)
  down t _ p hp := by
    rcases p with ⟨i,j⟩
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hp
    dsimp at hp
    exact ⟨j,by omega,Prod.ext (by dsimp; omega) rfl⟩

theorem col_template (hk : k ≤ μ.colLen 0) : Template μ (fun i => (i,0)) k where
  mem _ ht := YoungDiagram.mem_iff_lt_colLen.mpr (ht.trans_le hk)
  inj s t hst _ := fun he => hst.ne (congrArg Prod.fst he)
  down t _ p hp := by
    rcases p with ⟨i,j⟩
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hp
    dsimp at hp
    exact ⟨i,by omega,Prod.ext rfl (by dsimp; omega)⟩

theorem long_row (h : UnitaryRep ρ) (e : Joint ρ x v) (hv : v ≠ 0)
    (hk : k ≤ (diagram x).rowLen 0) : v ∈ symmetrySpan ρ 1 k := by
  have hx : Weight ρ x := ⟨v,hv,e⟩
  refine symmetry_of_template h e hv ((hk.trans (rowLen_le _ _)).trans_eq (hx.size h))
    (row_template hk) (by norm_num) (fun l _ => ?_)
  simp [content]

theorem long_col (h : UnitaryRep ρ) (e : Joint ρ x v) (hv : v ≠ 0)
    (hk : k ≤ (diagram x).colLen 0) : v ∈ symmetrySpan ρ (-1) k := by
  have hx : Weight ρ x := ⟨v,hv,e⟩
  refine symmetry_of_template h e hv ((hk.trans (colLen_le _ _)).trans_eq (hx.size h))
    (col_template hk) (by norm_num) (fun l _ => ?_)
  simp [content]

end QuantumSwitch.Young
