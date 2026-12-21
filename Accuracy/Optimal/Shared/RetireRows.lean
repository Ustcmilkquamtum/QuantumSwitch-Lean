import Accuracy.Optimal.Shared.Retire

/-!
# Residual row cutoff after a helper enters memory

Every symmetric R-subset of the old sites kills the state. An R-set
with nonzero retiring amplitude must therefore contain the new site.
Consequently every symmetric R-subset of the remaining sites already
kills the output. In particular one retirement per insertion suffices.
-/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n R : ℕ}
    {a : Fin n} {ξ : Words n T → ℂ}

def BeforeCut (a : Fin n) (R : ℕ) (ξ : Words n T → ℂ) : Prop :=
  ∀ s : Finset (Fin n), s.card = R → a ∉ s → subsetSym (wires T n) s *ᵥ ξ = 0

theorem BeforeCut.norm (hx : BeforeCut a R ξ) (hr : 0 < R) :
    BeforeCut a R (retireRoot T n R *ᵥ ξ) := by
  intro s hs he
  rw [mulVec_mulVec,← (subsetSym_commute (retireRoot_wires hr) s).eq,
    ← mulVec_mulVec,hx s hs he,mulVec_zero]

theorem BeforeCut.rows (hx : BeforeCut a R ξ) :
    rowCut T n R *ᵥ ξ = ξ := by
  apply rowCut_fixed_of_sym_zero
  intro s hs
  have ht : R ≤ (s.erase a).card := by
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha,hs,Nat.add_sub_cancel]
    · rw [Finset.erase_eq_of_notMem ha,hs]; omega
  obtain ⟨t,hts,ht⟩ := Finset.exists_subset_card_eq ht
  have he : subsetSym (wires T n) t * subsetSym (wires T n) s =
      subsetSym (wires T n) s := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    apply subsetSym_fixed
    exact fun i hi j hj hh => subsetSym_symmetric _ _ _ i
      ((Finset.erase_subset _ _) (hts hi)) j ((Finset.erase_subset _ _) (hts hj)) hh
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,subsetSym_adjoint (wires_unitary T n),
    subsetSym_adjoint (wires_unitary T n)] at hh
  rw [← hh,← mulVec_mulVec,hx t ht (fun ha => Finset.notMem_erase _ _ (hts ha)),mulVec_zero]

theorem removeRow_vec (s : Finset (Fin n)) (v : T → ℂ)
    (w : Words (n-s.card) T → ℂ) (x : Words n T) :
    ((removeRow s v)ᴴ *ᵥ w) x = (∏ i ∈ s, v (x i)) * w (x ∘ outside s) := by
  simp only [mulVec,dotProduct,removeRow_adjoint,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem removeRow_sym (s : Finset (Fin n)) (v : T → ℂ) :
    removeRow s v * subsetSym (wires T n) s = removeRow s v := by
  have he : subsetSym (wires T n) s * (removeRow s v)ᴴ = (removeRow s v)ᴴ := by
    apply mulVec_injective
    funext w
    rw [← mulVec_mulVec]
    apply subsetSym_fixed
    intro i hi j hj _
    rw [S,one_smul]
    let g := swap (⟨i,hi⟩ : s) ⟨j,hj⟩
    have hg : Perm.ofSubtype g = swap i j := Perm.ofSubtype_swap_eq _ _
    funext x
    rw [← hg,wires_mul,removeRow_vec,removeRow_vec]
    have h : (x ∘ Perm.ofSubtype g) ∘ outside s = x ∘ outside s := by
      funext t
      simp only [Function.comp_apply,Perm.ofSubtype_apply_of_not_mem _ (outside_notMem s t)]
    rw [h]
    congr 1
    rw [← Finset.prod_attach,← Finset.prod_attach s]
    exact Fintype.prod_equiv g _ _ fun t => by
      rw [Function.comp_apply,Perm.ofSubtype_apply_of_mem _ t.property]
  have hh := congrArg Matrix.conjTranspose he
  rwa [conjTranspose_mul,conjTranspose_conjTranspose,subsetSym_adjoint (wires_unitary T n)] at hh

theorem removeRow_out_sym (s : Finset (Fin n)) (v : T → ℂ)
    {t : Finset (Fin (n-s.card))} {w : Words (n-s.card) T → ℂ}
    (hw : SymmetricOn (wires T (n-s.card)) 1 t w) :
    SymmetricOn (wires T n) 1 (t.image (outside s)) ((removeRow s v)ᴴ *ᵥ w) := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hh := hw i hi j hj (fun hij => hab (congrArg (outside s) hij))
  rw [one_smul,S] at hh ⊢
  funext x
  have he : (x ∘ swap (outside s i) (outside s j)) ∘ outside s =
      (x ∘ outside s) ∘ swap i j := by
    funext k
    simp only [Function.comp_apply,(outside s).injective.swap_apply]
  have hx := congrFun hh (x ∘ outside s)
  rw [wires_mul] at hx
  rw [wires_mul,removeRow_vec,removeRow_vec,he,hx]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hn (z) : k ≠ outside s z := fun h => outside_notMem s z (h ▸ hk)
  rw [Function.comp_apply,swap_apply_of_ne_of_ne (hn _) (hn _)]

theorem BeforeCut.remove (hx : BeforeCut a R ξ) (hr : 0 < R)
    {s : Finset (Fin n)} (hs : s.card = R) (v : T → ℂ) :
    rowCut T (n-s.card) (R-1) *ᵥ (removeRow s v *ᵥ ξ) = removeRow s v *ᵥ ξ := by
  by_cases ha : a ∈ s
  · apply rowCut_fixed_of_sym_zero
    intro t ht
    let u := t.image (outside s)
    have hu : u.card = R :=
      (Finset.card_image_of_injective _ (outside s).injective).trans (by omega)
    have hn : a ∉ u := by
      intro hh
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      exact outside_notMem s i (hi ▸ ha)
    have he : subsetSym (wires T n) u *
        ((removeRow s v)ᴴ * subsetSym (wires T (n-s.card)) t) =
          (removeRow s v)ᴴ * subsetSym (wires T (n-s.card)) t := by
      apply mulVec_injective
      funext w
      rw [← mulVec_mulVec,← mulVec_mulVec]
      exact subsetSym_fixed (removeRow_out_sym s v (subsetSym_symmetric _ _ _))
    have hh := congrArg Matrix.conjTranspose he
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,
      subsetSym_adjoint (wires_unitary _ _)] at hh
    rw [mulVec_mulVec,← hh,← mulVec_mulVec,hx u hu hn,mulVec_zero]
  · rw [← removeRow_sym s v,← mulVec_mulVec,hx s hs ha,mulVec_zero,mulVec_zero]

theorem SphereRule.kraus_rows [Nonempty T] (F : SphereRule T n (3*R))
    (hx : BeforeCut a R ξ) (hr : 0 < R) {s : Finset (Fin n)}
    (hs : s.card = R) (j : Fin F.size) :
    rowCut T (n-s.card) (R-1) *ᵥ (F.kraus s j *ᵥ ξ) = F.kraus s j *ᵥ ξ := by
  rw [kraus,← mulVec_mulVec,rowMap,smul_mulVec,mulVec_smul,(hx.norm hr).remove hr hs]

end QuantumSwitch.Accuracy.Optimal.Shared
