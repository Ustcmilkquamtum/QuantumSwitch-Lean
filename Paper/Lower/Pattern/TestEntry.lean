import Paper.Lower.Pattern.Pair
import Paper.Lower.Reverse.Tests

/-!
# The entry formula of the three normalized Bell projectors
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X L : Register} (c : Comb T X (L.tensor T) n)
  (l : L) {p t : Fin n}

def route (p t : Fin n) (y : Site n → T) (a b u : T) :=
  update (update (update (update (update (update y
    (half p) u) (stored t) u) (half t) b) target b) ref a) (stored p) a

theorem route_slot (hpt : p ≠ t) (v : History c) (y : Site n → T)
    (k : c.env) (a b u : T) :
    pack c v (route p t y a b u,(k,l)) =
      slotState c l p t v (fun i => (y (stored i),y (half i))) k a b u := by
  have he : (fun i => (route p t y a b u (stored i),route p t y a b u (half i))) =
      pair p t (fun i => (y (stored i),y (half i))) (a,u) (u,b) := by
    funext i
    by_cases hp : i = p
    · subst i; simp [route, half, stored, ref, target,hpt]
    by_cases ht : i = t
    · subst i; simp [route, half, stored, ref, target,hpt.symm,pair_right hpt]
    simp [route, half, stored, ref, target,hp,ht,pair_other hp ht]
  rw [pack_apply,he]
  simp [slotState,route,half,stored,ref,target]

theorem test_entry (hpt : p ≠ t) (v : History c) (a b : T)
    (h : Fin n → T × T) (k : c.env) :
    test c p t v (a,h,k,l,b) =
      if (h p).2 = (h t).1 ∧ (h t).2 = b ∧ a = (h p).1 then
        β T ^ 6 * ∑ x, ∑ z, ∑ u, slotState c l p t v h k x z u else 0 := by
  let y := (layout c (a,h,k,l,b)).1
  change Q p t (R t (P p (pack c v))) (y,(k,l)) = _
  have hg (x z u : T) : pack c v (route p t y x z u,(k,l)) = slotState c l p t v h k x z u :=
    route_slot c l hpt v y k x z u
  unfold route at hg
  unfold Q R P
  simp only [link_apply (show half p ≠ stored t by simp [half,stored]),
    link_apply (show half t ≠ target by simp [half,target]),
    link_apply (show ref ≠ stored p by simp [ref,stored]), hg]
  have hy₁ : y (half p) = (h p).2 := rfl
  have hy₂ : y (stored t) = (h t).1 := rfl
  have hy₃ : y (half t) = (h t).2 := rfl
  have hy₄ : y target = b := rfl
  have hy₅ : y ref = a := rfl
  have hy₆ : y (stored p) = (h p).1 := rfl
  simp only [update_of_ne (show half t ≠ stored t by simp [half,stored]),
    update_of_ne (show half t ≠ half p by simp [half,hpt.symm]),
    update_of_ne (show target ≠ stored t by simp [target,stored]),
    update_of_ne (show target ≠ half p by simp [target,half]),
    update_of_ne (show ref ≠ target (n := n) by simp [ref,target]),
    update_of_ne (show ref ≠ half t by simp [ref,half]),
    update_of_ne (show ref ≠ stored t by simp [ref,stored]),
    update_of_ne (show ref ≠ half p by simp [ref,half]),
    update_of_ne (show stored p ≠ target by simp [target,stored]),
    update_of_ne (show stored p ≠ half t by simp [half,stored]),
    update_of_ne (show stored p ≠ stored t by simp [stored,hpt]),
    update_of_ne (show stored p ≠ half p by simp [half,stored]),
    hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,ite_and]
  by_cases ht : (h p).2 = (h t).1
  · by_cases hb : (h t).2 = b
    · by_cases ha : a = (h p).1
      · simp only [ht,hb,ha,ite_true,← Finset.mul_sum]
        rw [show β T ^ 6 = ((Fintype.card T : ℂ)⁻¹)^3 by rw [← β_square]; ring]
        have he : (∑ u, ∑ z, ∑ x, slotState c l p t v h k x z u) =
            ∑ x, ∑ z, ∑ u, slotState c l p t v h k x z u := by
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [he]
        ring
      · simp [ht,hb,ha]
    · simp [ht,hb]
  · simp [ht]

end

end QuantumSwitch.Paper.Lower.Pattern
