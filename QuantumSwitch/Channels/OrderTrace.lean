import QuantumSwitch.Channels.Ordering

/-! # Normalization of every permutation channel -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Orders

variable {L T I : Type} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
  [Fintype I]

/-- Exchange one coordinate of a tuple with an external index. -/
def exchange (i : L) : ((L → I) × I) ≃ ((L → I) × I) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨k,j⟩; simp
  right_inv := by rintro ⟨k,j⟩; simp

theorem sum_update (i : L) (f : (L → I) → ℂ) :
    ∑ k, ∑ j, f (Function.update k i j) = (Fintype.card I : ℂ) * ∑ k, f k := by
  calc
    _ = ∑ p : (L → I) × I, f ((exchange i p).1) := by
      rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : (L → I) × I, f p.1 := (exchange i).sum_comp (fun p => f p.1)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

variable (K : L → I → CMatrix T)
variable (hK : ∀ i, MatrixMap.IsTracePreserving (MatrixMap.ofKraus (K i)))

def contribution (ρ : CMatrix T) (l : List L) (k : L → I) : ℂ :=
  let A := sequence (fun i => K i (k i)) l
  (A * ρ * Aᴴ).trace

include hK in
theorem contribution_sum (ρ : CMatrix T) (l : List L) (hl : l.Nodup) :
    (Fintype.card I : ℂ) ^ l.length * (∑ k, contribution K ρ l k) =
      (Fintype.card I : ℂ) ^ Fintype.card L * ρ.trace := by
  induction l with
  | nil => simp [contribution, sequence]
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    have step (k : L → I) :
        ∑ j, contribution K ρ (i :: l) (Function.update k i j) = contribution K ρ l k := by
      let X := fun a => K a (k a)
      have hseq (j : I) :
          sequence (fun a => K a (Function.update k i j a)) l = sequence X l := by
        refine (sequence_linear _ h).congr _ _ ?_
        intro a ha
        have hne : a ≠ i := fun e => hi (e ▸ List.mem_toFinset.mp ha)
        simp [X, Function.update_of_ne hne]
      have ht := hK i (sequence X l * ρ * (sequence X l)ᴴ)
      simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum] at ht
      simp only [contribution, sequence, Function.update_self, hseq,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simpa only [Matrix.mul_assoc, X] using ht
    rw [List.length_cons, pow_succ, mul_assoc, ← sum_update i]
    simp_rw [step]
    exact ih h

include hK in
theorem contribution_full [Nonempty I] (ρ : CMatrix T) (l : List L)
    (h : l.Nodup) (hmem : ∀ i, i ∈ l) :
    ∑ k, contribution K ρ l k = ρ.trace := by
  have hfin : l.toFinset = Finset.univ := by ext; simp [hmem]
  have hlen : l.length = Fintype.card L := by
    rw [← List.toFinset_card_of_nodup h, hfin, Finset.card_univ]
  have he := contribution_sum K hK ρ l h
  rw [hlen] at he
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ hn) he

namespace Enumeration

variable (e : Enumeration L)

def pick (k : L → I) : L → CMatrix T := fun i => K i (k i)

theorem controlled_block (X : L → CMatrix T) (ρ : CMatrix (Equiv.Perm L × T))
    (π σ : Equiv.Perm L) :
    (e.controlled X * ρ * (e.controlled X)ᴴ).submatrix (Prod.mk π) (Prod.mk σ) =
      sequence X (e.order.map π) * ρ.submatrix (Prod.mk π) (Prod.mk σ) *
        (sequence X (e.order.map σ))ᴴ := by
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, controlled, Matrix.of_apply]
  simp [ite_mul, apply_ite, Finset.sum_ite_irrel]

omit [Fintype I] in
theorem controlled_trace (k : L → I) (ρ : CMatrix (Equiv.Perm L × T)) :
    (e.controlled (pick K k) * ρ * (e.controlled (pick K k))ᴴ).trace =
      ∑ π : Equiv.Perm L, contribution K (ρ.submatrix (Prod.mk π) (Prod.mk π)) (e.order.map π) k := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => ?_
  exact congrArg Matrix.trace (e.controlled_block (pick K k) ρ π π)

include hK in
theorem trace_preserving [Nonempty I] :
    MatrixMap.IsTracePreserving (MatrixMap.ofKraus (fun k : L → I => e.controlled (pick K k))) := by
  intro ρ
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
    controlled_trace]
  rw [Finset.sum_comm, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun π _ =>
    contribution_full K hK _ _ (e.permuted_nodup π) (e.permuted_all π)

end Enumeration
end QuantumSwitch.Orders
