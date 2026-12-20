import Accuracy.Lower.Rare.Triple

/-!
# Equal weights for Bell bras and Bell projectors

The nonzero entries of the three-projector vector are indexed by the
two vacancies together with three common data indices. Their multiplicity
is exactly cancelled by the three Bell ket normalizations.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Function Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell bell_norm_sq)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other pair_left pair_right pair_last pair_eq)

variable {k n : ℕ} [NeZero k] (C : Protocol k n) (s t : Fin n)

abbrev Vacant := {z : Log C // z.1 s = choices k ∧ z.1 t = choices k}
abbrev Joined := Vacant C s t × Fin k × Fin k × Fin k

def join (p : Joined C s t) : RecordSpace C :=
  let u := p.2.1
  let v := p.2.2.1
  let x := p.2.2.2
  ((pair s t p.1.val.1 (replace,u,x) (replace,x,v),p.1.val.2),u,v)

variable {s t}

def vacate (hst : s ≠ t) (z : RecordSpace C) : Joined C s t :=
  (⟨(pair s t z.1.1 (choices k) (choices k),z.1.2),
    pair_left _ _ _ _ _,pair_right hst _ _ _⟩,z.2.1,z.2.2,(z.1.1 s).2.2)

theorem join_injective (hst : s ≠ t) : Injective (join C s t) := by
  apply LeftInverse.injective (g := vacate C hst)
  rintro ⟨⟨⟨h,l⟩,hs,ht⟩,u,v,x⟩
  change h s = choices k at hs
  change h t = choices k at ht
  simp [vacate,join,pair_eq h hs ht]

theorem tested_join (hst : s ≠ t) (v : Vector C) (p : Joined C s t) :
    tested C s t v (join C s t p) = bell k ^ 3 * hole C 0 s t v p.1.val := by
  rcases p with ⟨⟨⟨h,l⟩,hs,ht⟩,u,w,x⟩
  change h s = choices k at hs
  change h t = choices k at ht
  dsimp only [join]
  rw [tested_entry C hst _ _ _ _ _ (by rw [pair_left]) (by rw [pair_right hst])]
  simp [pair_right hst,pair_eq h hs ht]

theorem tested_out (hst : s ≠ t) (v : Vector C) (z : RecordSpace C)
    (hz : z ∉ Set.range (join C s t)) : tested C s t v z = 0 := by
  rcases z with ⟨⟨h,l⟩,a,b⟩
  by_cases hf : (h s).1 = replace ∧ (h t).1 = replace
  · rw [tested_entry C hst _ _ _ _ _ hf.1 hf.2]
    split
    · rename_i he
      exfalso
      apply hz
      have hs : h s = (replace,a,(h s).2.2) :=
        Prod.ext hf.1 (Prod.ext he.2.2.symm rfl)
      have ht : h t = (replace,(h s).2.2,b) :=
        Prod.ext hf.2 (Prod.ext he.1.symm he.2.1)
      exact ⟨vacate C hst ((h,l),a,b),by simp [join,vacate,pair_eq h hs ht]⟩
    · rfl
  exact ite_eq_right hf

theorem vacancy_sum (v : Vector C) :
    weight (hole C 0 s t v) = ∑ p : Vacant C s t, ‖hole C 0 s t v p.val‖^2 := by
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro z hz
  have h : ¬(z.1 s = choices k ∧ z.1 t = choices k) := fun he => hz ⟨⟨z,he⟩,rfl⟩
  simp [hole,h]

theorem hole_tested (hst : s ≠ t) (v : Vector C) :
    weight (hole C 0 s t v) = weight (tested C s t v) := by
  have h : ∑ p : Joined C s t, ‖bell k ^ 3 * hole C 0 s t v p.1.val‖ ^ 2 =
      weight (tested C s t v) := by
    refine Fintype.sum_of_injective (join C s t) (join_injective C hst) _ _ ?_ ?_
    · intro z hz
      simp [tested_out C hst v z hz]
    · intro z
      rw [tested_join C hst]
  rw [← h,vacancy_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hb : ‖bell k ^ 3‖ ^ 2 = (k : ℝ)⁻¹ ^ 3 := by
    rw [norm_pow, ← pow_mul, Nat.mul_comm, pow_mul, bell_norm_sq]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,norm_mul,mul_pow,hb,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

end QuantumSwitch.Accuracy.Lower.Rare
