import Paper.Lower.Environment.Weight

/-!
# Contracting a rectangular test against a list of environments
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n s : ℕ} {R E Z W : Type} {T X Y : Register}
  (c : Comb T X Y n) (ι : R ↪ E) (e : Fin s ↪o Fin n) (d : E)

def rearrange : Space c E (Z × W) ≃ Space c E Z × W where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def coordinates (v : Space c E Z → ℂ) (z : Space c E Z) : Words s R → ℂ :=
  fun a => v (z.1,overwrite e.toEmbedding z.2.1 (ι ∘ a),z.2.2)

variable [Fintype R] [DecidableEq E]

def contract (F : Matrix W (Words s R) ℂ) (v : Space c E Z → ℂ) :
    Space c E (Z × W) → ℂ :=
  fun x => if x.2.1 ∘ e = (fun _ => d) then
    (F *ᵥ coordinates c ι e v (x.1.1,x.2)) x.1.2 else 0

theorem contract_apply (F : Matrix W (Words s R) ℂ) (v : Space c E Z → ℂ)
    (z : Z) (w : W) (h : Fin n → E) (y : c.env × Y) :
    contract c ι e d F v ((z,w),h,y) = if h ∘ e = (fun _ => d) then
      ∑ a, F w a * v (z,overwrite e.toEmbedding h (ι ∘ a),y) else 0 := rfl

abbrev Fibers (Z : Type) :=
  {z : Space c E Z // (records c e).get z = (fun _ => d)}

variable [Fintype E] [Fintype Z] [Fintype W]

theorem contract_weight (F : Matrix W (Words s R) ℂ) (v : Space c E Z → ℂ) :
    weight (contract c ι e d F v) =
      ∑ z : Fibers c e d Z, weight (F *ᵥ coordinates c ι e v z.val) := by
  have : Nonempty E := ⟨d⟩
  rw [weight, ← Equiv.sum_comp (rearrange (E := E) (Z := Z) (W := W) c).symm,
    Fintype.sum_prod_type, (records c e).spread (fun _ => d)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (fun _ => d)]
  · have hz : (records c e).put z.val (fun _ => d) = z.val :=
      (congrArg ((records c e).put z.val) z.property.symm).trans ((records c e).put_get _)
    rw [hz]
    have he : z.val.2.1 ∘ e = (fun _ => d) := z.property
    simp [weight, rearrange, contract, he]
  · intro x _ hx
    have he : ((records c e).put z.val x).2.1 ∘ e ≠ (fun _ => d) := by
      change (records c e).get ((records c e).put z.val x) ≠ _
      rw [Block.get_put]
      exact hx
    simp [rearrange, contract, he]
  · simp

theorem contract_overlap (F : Matrix W (Words s R) ℂ) (v : Space c E Z → ℂ) :
    overlap v (lift c ι e (Fᴴ * F) v) = (weight (contract c ι e d F v) : ℂ) := by
  have : Nonempty E := ⟨d⟩
  rw [contract_weight, Complex.ofReal_sum, overlap,
    (records c e).spread (fun _ => d)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [lift, Block.act_on]
  let w := v ∘ (records c e).put z.val
  let U := inclusion (words ι s)
  have he : Uᴴ *ᵥ w = coordinates c ι e v z.val := by
    funext a
    simp [U, Matrix.mulVec, dotProduct, ite_mul]
    rfl
  change overlap w ((U * (Fᴴ * F) * Uᴴ) *ᵥ w) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjoint_pair, he,
    ← Matrix.mulVec_mulVec, adjoint_pair, Matrix.conjTranspose_conjTranspose, overlap_self]

end

end QuantumSwitch.Paper.Lower.Environment
