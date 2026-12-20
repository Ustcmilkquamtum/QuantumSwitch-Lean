import Accuracy.TwoSidedCorrection.Encoding

/-!
# Exact sender reconstruction in (84)

Transposition on the receivers is kept explicit. The identity holds for
arbitrary coefficient matrices, before the support, positivity and
normalization conditions are imposed.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Young Young.Bell Finset
open scoped Kronecker

noncomputable section

variable {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
  [DecidableEq T] [DecidableEq A] [DecidableEq B] {n : ℕ}

omit [DecidableEq A] in
theorem resource_map (p : Matrix A A ℂ) (w : Matrix A B ℂ) :
    (((1 : Matrix T T ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix B B ℂ)) * Program.embed T w =
      Program.embed T (p * w) := by
  ext ⟨⟨x,a⟩,b⟩ y
  by_cases h : x = y <;>
    simp [Program.embed, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, sum_ite_irrel, h]

omit [Fintype A] [DecidableEq A] in
theorem tensor_embedding (K : Matrix A (T × B) ℂ) (w : Matrix B B ℂ)
    (x : T) (a : A) (u : B) :
    ((K ⊗ₖ (1 : Matrix B B ℂ)) * Program.embed T w) (a,u) x =
      ∑ v, K a (x,v) * w v u := by
  simp [Program.embed, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul, sum_ite_irrel]

def unfiltered (z : Matrix (Words n T) (Words n T) ℂ) :=
  senderScale T n • pack fun s => z * (insertion T s)ᴴ

theorem sender_factor (p : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)
    (z : Matrix (Words n T) (Words n T) ℂ) :
    senderMap p z = unfiltered z * ((1 : Matrix T T ℂ) ⊗ₖ p) := by
  rw [unfiltered, Matrix.smul_mul, senderMap]
  rfl

theorem unfiltered_entry [Nonempty T] (z : Matrix (Words n T) (Words n T) ℂ)
    (a : Label n T) (x : T) (v : Words (n+1) T) :
    unfiltered z a (x,v) = encoding z (a,v) x := by
  have hd : (Real.sqrt (Fintype.card T) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  by_cases h : x = v a.1
  · simp [unfiltered, pack, encoding, Matrix.mul_apply, insertion_entry,
      apply_ite (starRingEnd ℂ), mul_ite, h, senderScale]
    field_simp
  · simp [unfiltered, pack, encoding, Matrix.mul_apply, insertion_entry, h]

theorem sender_identity [Nonempty T] (p w : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)
    (z : Matrix (Words n T) (Words n T) ℂ) :
    (senderMap p z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) * Program.embed T w =
      ((1 : Matrix (Label n T) (Label n T) ℂ) ⊗ₖ (p * w)ᵀ) * encoding z := by
  have h : (senderMap p z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) =
      (unfiltered z ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) *
        (((1 : Matrix T T ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix (Words (n+1) T) (Words (n+1) T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, sender_factor]
  rw [h, Matrix.mul_assoc, resource_map]
  ext ⟨a,u⟩ x
  rw [tensor_embedding, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [unfiltered_entry, Matrix.one_apply, ite_mul, sum_ite_irrel, mul_comm, -Matrix.transpose_mul]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
