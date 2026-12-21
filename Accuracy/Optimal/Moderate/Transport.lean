import Accuracy.Optimal.Moderate.PortMass

/-!
# Transporting a symmetric mass through a coordinate change

Intertwining the transpositions suffices, even for a rectangular map
whose norm is at most one.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {m n k : ℕ} {T G A : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype A] [Fintype G] [DecidableEq G] {whole : Bool}
    {e : Fin m ↪ Fin n} {B : Paper.Lower.Reverse.Block A (Words m T)}
    {L : Table n k G →ₗ[ℂ] (A → ℂ)}

def Transports (e : Fin m ↪ Fin n) (B : Paper.Lower.Reverse.Block A (Words m T))
    (whole : Bool) (L : Table n k G →ₗ[ℂ] (A → ℂ)) : Prop :=
  ∀ i j u, L (shufRep n k G whole (swap (e i) (e j)) *ᵥ u) =
    B.act (wires T m (swap i j)) (L u)

omit [Nonempty T] [Fintype A] in
theorem Transports.absorb (h : Transports e B whole L) (J : Finset (Fin m))
    (u : Table n k G) :
    B.act (subsetSym (wires T m) J) (L (averaging whole (J.map e) u)) =
      B.act (subsetSym (wires T m) J) (L u) := by
  let P := subsetSym (wires T m) J
  have he (i j : Fin m) (hi : i ∈ J) (hj : j ∈ J) :
      P * wires T m (swap i j) = P := by
    have hg := subsetSym_action (wires T m) J (swap (⟨i,hi⟩ : J) ⟨j,hj⟩)
    rw [Perm.ofSubtype_swap_eq] at hg
    have ha := congrArg Matrix.conjTranspose hg
    rw [Matrix.conjTranspose_mul,subsetSym_adjoint (wires_unitary _ _),wires_unitary,swap_inv] at ha
    exact ha
  have hw (g : Perm (J.map e)) :
      B.act P (L (shufRep n k G whole (Perm.ofSubtype g) *ᵥ u)) = B.act P (L u) := by
    induction g using Perm.swap_induction_on with
    | one => rw [map_one,map_one,one_mulVec]
    | swap_mul g i j _ ih =>
      obtain ⟨a,ha,hi⟩ := Finset.mem_map.mp i.property
      obtain ⟨b,hb,hj⟩ := Finset.mem_map.mp j.property
      rw [map_mul,map_mul,← mulVec_mulVec,Perm.ofSubtype_swap_eq,← hi,← hj,
        h a b,← B.act_mul,he a b ha hb,ih]
  change B.act P (L (averaging whole (J.map e) u)) = B.act P (L u)
  rw [averaging,subsetSym,smul_mulVec,sum_mulVec,map_smul,map_sum,map_smul,map_sum]
  simp only [hw,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Perm (J.map e))),one_smul]

theorem Transports.loss (h : Transports e B whole L) (hl : ∀ u, weight (L u) ≤ weight u)
    (r : ℕ) (u : Table n k G) :
    weight (L u - B.act (rowCut T m r) (L u)) ≤
      ∑ J ∈ Finset.univ.powersetCard (r+1), weight (averaging whole (J.map e) u) := by
  refine (block_mass B r (L u)).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [← h.absorb J u]
  exact ((B.projector (subsetSym_adjoint (wires_unitary _ _) J) (subsetSym_square _ _)).bound
    _).trans (hl _)

theorem Transports.subset (h : Transports e B whole L) (hl : ∀ u, weight (L u) ≤ weight u)
    {I : Finset (Fin n)} (hi : ∀ i, e i ∈ I) (r : ℕ) (u : Table n k G) :
    weight (L u - B.act (rowCut T m r) (L u)) ≤ symMass whole I (r+1) u := by
  refine (h.loss hl r u).trans ?_
  have hinj : Set.InjOn (fun J : Finset (Fin m) => J.map e)
      (↑((Finset.univ : Finset (Fin m)).powersetCard (r+1)) : Set (Finset (Fin m))) := fun _ _ _ _ h => Finset.map_injective e h
  rw [← Finset.sum_image (f := fun J => weight (averaging whole J u)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => weight_nonneg _)
  intro J hJ
  obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hJ
  refine Finset.mem_powersetCard.mpr ⟨?_,by rw [Finset.card_map,(Finset.mem_powersetCard.mp hK).2]⟩
  intro i h
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
  exact hi j


end QuantumSwitch.Accuracy.Optimal.Moderate
