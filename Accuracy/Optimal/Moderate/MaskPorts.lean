import Accuracy.Optimal.Moderate.Holds
import Accuracy.Optimal.Shared.RetireOrth

/-! # Tensor powers on the exposed first coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


def entire (n : ℕ) : Fin n ↪ Site n where
  toFun := stored
  inj' _ _ e := Option.some.inj (Sum.inl.inj e)

variable {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] in
theorem masked_split (I : Finset (Fin n)) (P : CMatrix T) (x : Words n T)
    (a : Words I.card T) (b : Words (n-I.card) T) :
    masked I P x ((Shared.split T I).symm (a,b)) =
      wordPower I.card P (x ∘ inside I) a * (if x ∘ outside I = b then 1 else 0) := by
  classical
  have hc : (∀ t, t ∉ I → x t = (Shared.split T I).symm (a,b) t) ↔
      x ∘ outside I = b := by
    constructor
    · intro h
      funext i
      exact (h _ (outside_notMem _ i)).trans (split_symm_outside _ _ _)
    · intro h t ht
      obtain ⟨j,rfl⟩ := exists_outside ht
      rw [split_symm_outside]
      exact congrFun h j
  rw [masked_entry,if_congr hc rfl rfl,wordPower,Words.tensor_entry]
  congr 1
  rw [← Finset.prod_subtype I (fun _ => Iff.rfl)
    (fun i => P (x i) ((Shared.split T I).symm (a,b) i)),← prod_inside]
  simp

omit [Fintype T] [DecidableEq T] in
theorem overwrite_split (I : Finset (Fin n)) (x : Site n → T) (a : Words I.card T) :
    overwrite (entire n) x ((Shared.split T I).symm (a,(x ∘ entire n) ∘ outside I)) =
      overwrite (xs I) x a := by
  funext j
  by_cases h : ∃ i, entire n i = j
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_in]
    by_cases hi : i ∈ I
    · obtain ⟨p,rfl⟩ := exists_inside hi
      rw [split_symm_inside]
      exact (overwrite_in (xs I) x a p).symm
    · obtain ⟨p,rfl⟩ := exists_outside hi
      rw [split_symm_outside,overwrite_out]
      · rfl
      · intro l e
        exact outside_notMem I p ((entire n).injective
          (show entire n (inside I l) = _ from e) ▸ inside_mem I l)
  · rw [overwrite_out _ (not_exists.mp h),overwrite_out]
    exact fun l e => h ⟨inside I l,e⟩

theorem mask_ports (I : Finset (Fin n)) (P : CMatrix T) (u : Wave n T G) :
    (ports (entire n)).act (masked I P) u = (ports (xs I)).act (wordPower I.card P) u := by
  funext ⟨x,z⟩
  simp only [Block.act_apply,ports]
  rw [← (Shared.split T I).symm.sum_comp,Fintype.sum_prod_type]
  simp only [masked_split,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,overwrite_split]
  rfl

theorem mask_site (i : Fin n) (P : CMatrix T) (u : Wave n T G) :
    (ports (entire n)).act (masked {i} P) u = (site (stored i)).act P u := by
  classical
  funext ⟨x,z⟩
  let y : Words n T := x ∘ entire n
  let d := (funSplitAt i T y).2
  have eq (a : T) : fill i a d = update y i a := by
    have e : fill i (y i) d = y := (funSplitAt i T).symm_apply_apply y
    exact (update_fill i (y i) a d).symm.trans (congrArg (fun v => update v i a) e)
  have h (a : T) (b : ExceptAt i T) :
      (∀ j, j ∉ ({i} : Finset (Fin n)) → y j = fill i a b j) ↔ d = b := by
    constructor
    · intro e
      funext j
      exact (e j (by simpa using j.property)).trans
        (congrFun (congrArg Prod.snd ((funSplitAt i T).apply_symm_apply (a,b))) j)
    · rintro rfl j hj
      rw [eq,update_of_ne (by simpa using hj)]
  have he (a : T) (b : ExceptAt i T) :
      masked {i} P y (fill i a b) = if d = b then P (y i) a else 0 := by
    rw [masked_entry,if_congr (h a b) rfl rfl,
      ← Finset.prod_subtype {i} (fun _ => Iff.rfl) (fun j => P (y j) (fill i a b j))]
    simp
  simp only [Block.act_apply,ports,site]
  rw [sum_fill i,Finset.sum_comm]
  change ∑ a, ∑ b, masked {i} P y (fill i a b) *
    u (overwrite (entire n) x (fill i a b),z) = _
  simp only [he,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,eq]
  unfold y
  simp only [overwrite_selected]
  rfl

end QuantumSwitch.Accuracy.Optimal.Moderate
