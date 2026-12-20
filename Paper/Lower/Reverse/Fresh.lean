import Paper.Lower.Reverse.Sector

/-!
# The first successful test leaves the new half independent of every earlier input
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {n : ℕ} {T X L : Register} {c : Comb T X (L.tensor T) n}
  {p t : Fin n} {u v : Output c} {b : Base T (T × T) n}

theorem gram_fresh (c : Comb T X (L.tensor T) n) (a d : T)
    {A B : Family T (T × T) n} (hA : released b p A) (hB : released b p B) :
    gram c A (update B p (halfCell a d (B p))) =
      (if a = d then (Fintype.card T : ℂ)⁻¹ else 0) • gram c A B := by
  obtain ⟨L,hL⟩ := gram_local c A B p (fun j hj => by
    rw [hA.1 j hj, hB.1 j hj, b.iso])
  obtain ⟨C,hC⟩ := hA.2
  obtain ⟨D,hD⟩ := hB.2
  have h0 := hL (A p) (B p)
  have h1 := hL (A p) (halfCell a d (B p))
  simp only [update_eq_self] at h0 h1
  rw [h1, h0, hC, hD, halfCell_inner, map_smul]

theorem fresh_cell (a d : T) (hu : u ∈ slice c (released b p))
    (hv : v ∈ slice c (released b p)) :
    overlap u (cell (half p) a d v) =
      (if a = d then (Fintype.card T : ℂ)⁻¹ else 0) * overlap u v := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨A,hA,r,x,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨B,hB,s,y,rfl⟩ := hv
      rw [half_atom, pack_overlap, pack_overlap, atom_pair, atom_pair, gram_fresh c a d hA hB]
      split <;> simp
    | zero => simp
    | add _ _ _ _ hi hj =>
      rw [map_add, overlap_add_right, overlap_add_right, hi, hj, mul_add]
    | smul z _ _ hi =>
      rw [map_smul, overlap_smul_right, overlap_smul_right, hi, mul_left_comm]
  | zero => simp
  | add _ _ _ _ hi hj =>
    rw [overlap_add_left, overlap_add_left, hi, hj, mul_add]
  | smul z _ _ hi =>
    rw [overlap_smul_left, overlap_smul_left, hi, mul_left_comm]

theorem fresh_Q (h : t < p) (hv : v ∈ slice c (released b p)) :
    weight (Q p t v) = (Fintype.card T : ℝ)⁻¹ ^ 2 * weight v := by
  apply Complex.ofReal_injective
  rw [← (Q_proj p t).expectation, Q, link_eq, overlap_smul_right]
  simp only [overlap_sum_right, fresh_cell _ _ hv (stored_released _ _ h hv), ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ← overlap_sum_right, cell_sum, overlap_self]
  push_cast
  ring

theorem fresh_pair (h : t < p) (hv : v ∈ slice c (released b p)) :
    weight (Q p t (R t v)) ≤ (Fintype.card T : ℝ)⁻¹ ^ 2 * weight v := by
  rw [QR h.ne', ← fresh_Q h hv]
  exact (R_proj t).bound _

end

end QuantumSwitch.Paper.Lower.Reverse
