import Accuracy.Optimal.Moderate.WaveMass

/-! # Deleting ports can only shorten the first row -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {m n h g k : ℕ} {S T G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
  {I J : Finset (Fin n)} {s t : Fin n}

section
variable {U V : Type} (B : Block U (Words m T)) (C : Block V (Words n T))

omit [DecidableEq T] in
theorem block_zero_iff {P : CMatrix (Words m T)} {v : U → ℂ} :
    B.act P v = 0 ↔ ∀ x, P *ᵥ (v ∘ B.put x) = 0 := by
  refine ⟨fun h x => ?_,fun h => ?_⟩
  · funext i
    rw [← B.act_on,h]
    rfl
  · funext x
    have he := congrFun (h x) (B.get x)
    rwa [← B.act_on,B.put_get] at he

omit [DecidableEq T] in
theorem block_fix_iff {P : CMatrix (Words m T)} {v : U → ℂ} :
    B.act P v = v ↔ ∀ x, P *ᵥ (v ∘ B.put x) = v ∘ B.put x := by
  refine ⟨on_block B,fun h => ?_⟩
  funext x
  have he := congrFun (h x) (B.get x)
  rwa [← B.act_on,B.put_get,Function.comp_apply,B.put_get] at he

theorem block_hereditary (e : Fin m ↪ Fin n) (L : (V → ℂ) →ₗ[ℂ] (U → ℂ))
    (hs : ∀ i j v, L (C.act (wires T n (swap (e i) (e j))) v) =
      B.act (wires T m (swap i j)) (L v)) {v : V → ℂ}
    (hv : C.act (rowCut T n h) v = v) : B.act (rowCut T m h) (L v) = L v := by
  rw [block_fix_iff]
  intro x
  apply rowCut_fixed_of_sym_zero
  intro s hcard
  suffices B.act (subsetSym (wires T m) s) (L v) = 0 from (block_zero_iff B).mp this x
  let P := subsetSym (wires T m) s
  have he (i j : Fin m) (hi : i ∈ s) (hj : j ∈ s) :
      P * wires T m (swap i j) = P := by
    have hg := subsetSym_action (wires T m) s (swap (⟨i,hi⟩ : s) ⟨j,hj⟩)
    rw [Perm.ofSubtype_swap_eq] at hg
    have ha := congrArg Matrix.conjTranspose hg
    rw [Matrix.conjTranspose_mul,subsetSym_adjoint (wires_unitary _ _),wires_unitary,swap_inv] at ha
    exact ha
  have hw (g : Perm (s.map e)) :
      B.act P (L (C.act (wires T n (Perm.ofSubtype g)) v)) = B.act P (L v) := by
    induction g using Perm.swap_induction_on with
    | one => rw [map_one,map_one,C.act_one]
    | swap_mul g i j _ ih =>
      obtain ⟨a,ha,hi⟩ := Finset.mem_map.mp i.property
      obtain ⟨b,hb,hj⟩ := Finset.mem_map.mp j.property
      rw [map_mul,map_mul,C.act_mul,Perm.ofSubtype_swap_eq,← hi,← hj,
        hs a b,← B.act_mul,he a b ha hb,ih]
  have hz : C.act (subsetSym (wires T n) (s.map e)) v = 0 := by
    rw [block_zero_iff]
    exact fun y => rowCut_fixed_iff_sym_zero.mp (on_block C hv y) _ (by rw [Finset.card_map,hcard])
  have hm : B.act P (L (C.act (subsetSym (wires T n) (s.map e)) v)) =
      B.act P (L v) := by
    have hscale (a : ℂ) (M : CMatrix (Words n T)) : C.act (a • M) v = a • C.act M v := by
      funext z
      simp [Block.act_apply,Finset.mul_sum,mul_assoc]
    rw [subsetSym,hscale,C.act_sum,map_smul,map_sum,map_smul,map_sum]
    simp only [hw,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Perm (s.map e))),one_smul]
  rw [hz,map_zero,map_zero] at hm
  exact hm.symm

end

theorem shrink_row (hIJ : I ⊆ J) {u : Wave n T G}
    (hv : row (ys J) h u = u) : row (ys I) h u = u := by
  choose f hf using fun i : Fin I.card => exists_inside (hIJ (inside_mem I i))
  let e : Fin I.card ↪ Fin J.card := ⟨f,fun i j he =>
    (inside I).injective ((hf i).symm.trans ((congrArg (inside J) he).trans (hf j)))⟩
  have he (i : Fin I.card) : ys J (e i) = ys I i := congrArg half (hf i)
  refine block_hereditary (ports (ys I)) (ports (ys J)) e LinearMap.id ?_ hv
  intro i j v
  funext ⟨x,g⟩
  simp only [LinearMap.id_apply,ports_swap,he]


end QuantumSwitch.Accuracy.Optimal.Moderate
