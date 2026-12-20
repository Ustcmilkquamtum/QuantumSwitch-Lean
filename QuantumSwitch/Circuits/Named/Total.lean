import QuantumSwitch.Circuits.Basic

/-!
# Instrument normalization on the positive cone

Trace identities on positive inputs suffice. Polarization recovers the
complex linear identity used in the circuit library.
-/

open QIT Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Instrument

variable {ι : Type} [Fintype ι] {X : Register} {Y : ι → Register}

theorem zero_of_positive (L : CMatrix X →ₗ[ℂ] ℂ)
    (h : ∀ ρ, Matrix.PosSemidef ρ → L ρ = 0) (ρ : CMatrix X) : L ρ = 0 := by
  have add_adj (U : CMatrix X) : L U + L Uᴴ = 0 := by
    have e := h _ (Matrix.posSemidef_conjTranspose_mul_self (1 + U))
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, map_add, map_add, map_add,
      h _ Matrix.PosSemidef.one, h _ (Matrix.posSemidef_conjTranspose_mul_self U),
      zero_add, add_zero] at e
    exact e
  have e := add_adj (Complex.I • ρ)
  rw [Matrix.conjTranspose_smul, map_smul, map_smul, Complex.star_def,
    Complex.conj_I, smul_eq_mul, smul_eq_mul, neg_mul, ← sub_eq_add_neg,
    ← mul_sub] at e
  have e' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left Complex.I_ne_zero)
  have e'' := add_adj ρ
  rw [← e', ← two_mul] at e''
  exact (mul_eq_zero.mp e'').resolve_left two_ne_zero

theorem total_iff_positive (M : ∀ i, MatrixMap X (Y i)) :
    (∀ ρ, (∑ i, (M i ρ).trace) = ρ.trace) ↔
      ∀ ρ, Matrix.PosSemidef ρ → (∑ i, (M i ρ).trace) = ρ.trace := by
  refine ⟨fun h ρ _ => h ρ, fun h ρ => ?_⟩
  let L : CMatrix X →ₗ[ℂ] ℂ :=
    { toFun := fun σ => (∑ i, (M i σ).trace) - σ.trace
      map_add' := by
        intro a b
        simp only [map_add, Matrix.trace_add, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro z a
        simp only [map_smul, Matrix.trace_smul, ← Finset.smul_sum, RingHom.id_apply, smul_sub] }
  exact sub_eq_zero.mp (zero_of_positive (X := X) L
    (fun σ hσ => sub_eq_zero.mpr (h σ hσ)) ρ)

/-- Build a Lean instrument from CP elements and exactly the
positive-input normalization of S1.B. -/
def ofPositive (M : ∀ i, MatrixMap X (Y i))
    (cp : ∀ i, MatrixMap.IsCompletelyPositive (M i))
    (h : ∀ ρ, Matrix.PosSemidef ρ → (∑ i, (M i ρ).trace) = ρ.trace) : Instrument X Y :=
  ⟨M, cp, (total_iff_positive (X := X) (Y := Y) M).mpr h⟩

end QuantumSwitch.Instrument
