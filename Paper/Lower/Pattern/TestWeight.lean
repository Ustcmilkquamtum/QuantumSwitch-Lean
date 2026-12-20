import Paper.Lower.Pattern.TestEntry

/-!
# The Bell bras have the tested probability including the final control projection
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
  (l : L) (d : T × T) (p t : Fin n)

abbrev Holes := {o : Records c // o.1 p = d ∧ o.1 t = d}
abbrev Linked := Holes c d p t × T × T × T

def linked (z : Linked c d p t) : Space c (T × T) T :=
  let a := z.2.1
  let b := z.2.2.1
  let u := z.2.2.2
  (a,pair p t z.1.val.1 (a,u) (u,b),z.1.val.2,l,b)

variable {p t}

def reset (hpt : p ≠ t) (z : Space c (T × T) T) : Linked c d p t :=
  (⟨(pair p t z.2.1 d d,z.2.2.1),pair_left _ _ _ _ _,pair_right hpt _ _ _⟩,
    z.1,z.2.2.2.2,(z.2.1 p).2)

theorem linked_injective (hpt : p ≠ t) : Injective (linked c l d p t) := by
  apply LeftInverse.injective (g := reset c d hpt)
  rintro ⟨⟨⟨h,k⟩,ha,hb⟩,a,b,u⟩
  change h p = d at ha
  change h t = d at hb
  simp [reset,linked,pair_eq h ha hb]

theorem linked_value (hpt : p ≠ t) (v : History c) (z : Linked c d p t) :
    control c l (test c p t v) (linked c l d p t z) = β T ^ 3 * bras c l d p t v z.1.val := by
  rcases z with ⟨⟨⟨h,k⟩,ha,hb⟩,a,b,u⟩
  change h p = d at ha
  change h t = d at hb
  simp only [Reverse.control,linked,ite_true,test_entry c l hpt,pair_left,pair_right hpt,
    true_and,bras,ha,hb,slotState,pair_last]
  ring

theorem linked_out (hpt : p ≠ t) (v : History c) (z : Space c (T × T) T)
    (hz : z ∉ Set.range (linked c l d p t)) :
    control c l (test c p t v) z = 0 := by
  rcases z with ⟨a,h,k,l',b⟩
  change (if l' = l then test c p t v (a,h,k,l',b) else 0) = _
  split
  · rename_i h₁
    subst l'
    rw [test_entry c l hpt]
    split
    · rename_i hh
      exfalso
      apply hz
      have ha : h p = (a,(h p).2) := by simp [hh.2.2]
      have hb : h t = ((h p).2,b) := by simp [hh.1,← hh.2.1]
      exact ⟨reset c d hpt (a,h,k,l,b),by simp [reset,linked,pair_eq h ha hb]⟩
    · rfl
  · rfl

theorem bras_sum (v : History c) :
    weight (bras c l d p t v) =
      ∑ z : Holes c d p t, ‖bras c l d p t v z.val‖ ^ 2 := by
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro o ho
  have hh : ¬ (o.1 p = d ∧ o.1 t = d) := fun h => ho ⟨⟨o,h⟩,rfl⟩
  simp [bras,hh]

theorem bras_weight [Nonempty T] (hpt : p ≠ t) (v : History c) :
    weight (bras c l d p t v) = weight (control c l (test c p t v)) := by
  have hh : ∑ z : Linked c d p t, ‖β T ^ 3 * bras c l d p t v z.1.val‖ ^ 2 =
      weight (control c l (test c p t v)) := by
    refine Fintype.sum_of_injective (linked c l d p t) (linked_injective c l d hpt) _ _ ?_ ?_
    · intro z hz
      simp [linked_out c l d hpt v z hz]
    · intro z
      rw [linked_value c l d hpt]
  rw [← hh, bras_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hd : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : ‖β T ^ 3‖ ^ 2 = (Fintype.card T : ℝ)⁻¹ ^ 3 := by
    rw [norm_pow, ← pow_mul, Nat.mul_comm, pow_mul, β_weight]
  simp only [Fintype.card_prod, Nat.cast_mul, norm_mul, mul_pow, hb, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

end

end QuantumSwitch.Paper.Lower.Pattern
