import Paper.Lower.Reverse.Coordinates
import QuantumSwitch.Young.Bell.Output

/-!
# The collective sum of normalized Bell links is the Young-sector operator Γ
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix Young Young.Bell
open scoped Kronecker Matrix.Norms.L2Operator

variable {n : ℕ} {T S G : Type} [Fintype T] [DecidableEq T]

theorem contract_half (i : Fin n) (f : T × Words n T → ℂ) (w : Words n T) :
    ((J T i)ᴴ *ᵥ f) (restrict T i w) = (Real.sqrt (Fintype.card T) : ℂ)⁻¹ *
      ∑ x, f (x,update w i x) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (update w i x)]
  · have he : restrict T i (update w i x) = restrict T i w := by
      funext j
      exact update_of_ne j.2 _ _
    simp [he]
  · intro a _ ha
    have he : ¬ (x = a i ∧ restrict T i a = restrict T i w) := by
      rintro ⟨h,h'⟩
      apply ha
      funext j
      by_cases hj : j = i
      · simp [hj,h]
      · rw [update_of_ne hj]
        exact congrFun h' ⟨j,hj⟩
    simp [he]
  · simp

theorem pair_action (i : Fin n) (f : T × Words n T → ℂ) (z : T) (w : Words n T) :
    ((J T i * (J T i)ᴴ) *ᵥ f) (z,w) =
      if z = w i then (Fintype.card T : ℂ)⁻¹ * ∑ x, f (x,update w i x) else 0 := by
  rw [← Matrix.mulVec_mulVec]
  have hs : (Real.sqrt (Fintype.card T) : ℂ)⁻¹ * (Real.sqrt (Fintype.card T) : ℂ)⁻¹ =
      (Fintype.card T : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  rw [Matrix.mulVec, dotProduct]
  by_cases h : z = w i
  · simp only [J_entry, h, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, contract_half, ← mul_assoc, hs]
  · simp [h]

variable [DecidableEq S] (e : Fin n ↪ S) {z : S} (hz : ∀ i, e i ≠ z)

theorem paired_link (i : Fin n) (v : Vec S T G) :
    (paired e hz).act (J T i * (J T i)ᴴ) v = link z (e i) v := by
  funext ⟨x,g⟩
  rw [link_apply (hz i).symm]
  let f := fun a : T × Words n T => v (overwrite e (update x z a.1) a.2,g)
  change ((J T i * (J T i)ᴴ) *ᵥ f) (x z,x ∘ e) = _
  rw [pair_action]
  simp only [f, Function.comp_apply]
  have he (a : T) : overwrite e (update x z a) (update (x ∘ e) i a) =
      update (update x z a) (e i) a := by
    rw [← update_restrict e hz x a, overwrite_selected]
  simp only [he]

theorem paired_collective (v : Vec S T G) :
    (paired e hz).act (Γ T n) v = ∑ i, link z (e i) v := by
  rw [Γ, Block.act_sum]
  exact Finset.sum_congr rfl fun i _ => paired_link e hz i v

end

end QuantumSwitch.Paper.Lower.Reverse
