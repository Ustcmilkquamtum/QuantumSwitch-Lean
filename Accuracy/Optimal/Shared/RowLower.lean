import Accuracy.Optimal.Shared.RowCut
import Accuracy.Optimal.Shared.SubsetSym

/-!
# Lower bounds from symmetric-subset tests

For a positive test invariant under tensor permutations, a form bound on
each symmetric subset gives the same bound on the sum of their ranges.
No independence or mutual orthogonality of the subsets is required.
-/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {n h : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {v : Words n T → ℂ} {A : CMatrix (Words n T)}

theorem subsetSym_commute {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Perm (Fin n) →* CMatrix E} {B : CMatrix E}
    (hb : ∀ g, Commute B (ρ g)) (s : Finset (Fin n)) :
    Commute B (subsetSym ρ s) := by
  unfold Commute SemiconjBy subsetSym
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => (hb _).eq)

theorem rowCut_fixed_of_sym_zero
    (hz : ∀ s : Finset (Fin n), s.card = h+1 →
        subsetSym (wires T n) s *ᵥ v = 0) : rowCut T n h *ᵥ v = v := by
  have ortho (u : Words n T → ℂ) (hu : u ∈ symmetrySpan (wires T n) 1 (h+1)) :
      star v ⬝ᵥ u = 0 := by
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s,hs,he⟩ := hw
      have ha := hermitian_pair (subsetSym_adjoint (wires_unitary T n) s) v w
      rwa [subsetSym_fixed he,hz s hs,star_zero,zero_dotProduct] at ha
    | zero => rw [dotProduct_zero]
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,add_zero]
    | smul c x _ hx => rw [dotProduct_smul,hx,smul_zero]
  let P := 1 - rowCut T n h
  have ha : Pᴴ = P := by unfold P; rw [conjTranspose_sub,conjTranspose_one,rowCut_adjoint]
  have he : P * P = P := by
    unfold P
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,rowCut_square,
      sub_self,sub_zero]
  have hz' := ortho _ (outside_rows T n h (show P *ᵥ v ∈ LinearMap.range P.toLin' from ⟨v,rfl⟩))
  have hw := hermitian_pair ha v (P *ᵥ v)
  rw [mulVec_mulVec,he,hz'] at hw
  have hv := dotProduct_star_self_eq_zero.mp hw.symm
  unfold P at hv
  rw [sub_mulVec,one_mulVec] at hv
  exact (sub_eq_zero.mp hv).symm

theorem rowCut_fixed_iff_sym_zero :
    rowCut T n h *ᵥ v = v ↔
       ∀ s : Finset (Fin n), s.card = h+1 → subsetSym (wires T n) s *ᵥ v = 0 := by
  refine ⟨?_,rowCut_fixed_of_sym_zero⟩
  intro hv s hs
  rw [← hv,mulVec_mulVec,← (subsetSym_commute (rowCut_perm T n h) s).eq,← mulVec_mulVec]
  exact rowCut_kill_symmetric hs (subsetSym_symmetric _ _ _)

theorem row_lower_of_symmetric (h : ℕ) (c : ℝ)
    (ha : 0 ≤ A) (hp : ∀ g, Commute A (wires T n g))
    (hl : ∀ (s : Finset (Fin n)) (u : Words n T → ℂ), s.card = h+1 →
      SymmetricOn (wires T n) 1 s u →
      star u ⬝ᵥ (c • u) ≤ star u ⬝ᵥ A *ᵥ u) :
    c • (1 - rowCut T n h) ≤ A := by
  let B := c • (1 - rowCut T n h) - A
  have bh : B.IsHermitian := by
    unfold B
    rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,
      conjTranspose_sub,conjTranspose_one,rowCut_adjoint,(Matrix.nonneg_iff_posSemidef.mp ha).isHermitian.eq]
  have bc (g : Perm (Fin n)) : Commute B (wires T n g) := by
    unfold B Commute SemiconjBy
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,(rowCut_perm T n h g).eq,(hp g).eq]
  apply sub_nonpos.mp
  suffices B ≤ (0 : ℝ) • (1 : CMatrix (Words n T)) by simpa only [zero_smul] using this
  apply le_of_eigen bh
  intro t v hv he
  by_contra! ht
  have pos (u : Words n T → ℂ) (hu : u ≠ 0) (he' : B *ᵥ u = t • u) :
      star u ⬝ᵥ A *ᵥ u < star u ⬝ᵥ (c • ((1 - rowCut T n h) *ᵥ u)) := by
    have hz : 0 < star u ⬝ᵥ B *ᵥ u := by
      rw [he',dotProduct_smul]
      exact smul_pos ht (dotProduct_star_self_pos_iff.mpr hu)
    unfold B at hz
    rw [sub_mulVec,smul_mulVec,dotProduct_sub] at hz
    exact sub_pos.mp hz
  have hz : rowCut T n h *ᵥ v = v := by
    apply rowCut_fixed_of_sym_zero
    intro s hs
    let P := subsetSym (wires T n) s
    have he' : B *ᵥ (P *ᵥ v) = t • (P *ᵥ v) := by
      rw [mulVec_mulVec,(subsetSym_commute bc s).eq,← mulVec_mulVec,he,mulVec_smul]
    by_contra hn
    have hsym := subsetSym_symmetric (wires T n) s v
    have hu := pos _ hn he'
    rw [sub_mulVec,one_mulVec,rowCut_kill_symmetric hs hsym,sub_zero] at hu
    exact (hl s _ hs hsym).not_gt hu
  have hu := pos _ hv he
  rw [sub_mulVec,one_mulVec,hz,sub_self,smul_zero,dotProduct_zero] at hu
  exact ((Matrix.nonneg_iff_posSemidef.mp ha).dotProduct_mulVec_nonneg v).not_gt hu

theorem symTotal_lower (T : Type) [Fintype T] [DecidableEq T] (n h r : ℕ) :
    ((h+1).choose r : ℝ) • (1 - rowCut T n h) ≤ symTotal (wires T n) r := by
  apply row_lower_of_symmetric h _ (symTotal_pos (wires_unitary T n) r)
    (symTotal_commute (wires_unitary T n) r)
  intro s u hs he
  let D := ∑ t ∈ s.powersetCard r, subsetSym (wires T n) t
  have hd : D *ᵥ u = ((h+1).choose r : ℝ) • u := by
    unfold D
    rw [sum_mulVec]
    have hs' : ∀ t ∈ s.powersetCard r, subsetSym (wires T n) t *ᵥ u = u := by
      intro t ht
      have hts := (Finset.mem_powersetCard.mp ht).1
      exact subsetSym_fixed (fun i hi j hj hij => he i (hts hi) j (hts hj) hij)
    rw [Finset.sum_congr rfl hs',Finset.sum_const,Finset.card_powersetCard,hs,
      Nat.cast_smul_eq_nsmul]
  have hle : D ≤ symTotal (wires T n) r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp ht).2⟩
    · exact fun t _ _ => subsetSym_pos (wires_unitary T n) _
  have hh := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u
  rwa [sub_mulVec,hd,dotProduct_sub,sub_nonneg] at hh

end QuantumSwitch.Accuracy.Optimal.Shared
