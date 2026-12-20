import Paper.Lower.Pattern.Differential
import Paper.Lower.Pattern.Tagged

/-!
# The active A and B lists in a fixed replacement pattern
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

open MvPolynomial

variable {T : Register} {R E : Type} [Fintype R] [DecidableEq E]
  {n : ℕ} (ι : R ↪ E) (A B : Finset (Fin n)) (G : Family T E n)

def filling (W V : Matrix (T × R) T ℂ) : Family T E n :=
  fun p => if p ∈ A then embed ι (block W) else if p ∈ B then embed ι (block V) else G p

def slots (h : Fin n → E) (p : Fin n) : Slot T R :=
  if p ∈ A then tagged ι Sum.inl (h p)
  else if p ∈ B then tagged ι Sum.inr (h p)
  else (G p (h p)).map C

theorem slots_value (W V : Matrix (T × R) T ℂ) (h : Fin n → E) (p : Fin n) :
    (slots ι A B G h p).map (bvalue W V) = filling ι A B G W V p (h p) := by
  rw [slots, filling]
  split
  · exact (tagged_value ι W V _).1
  split
  · exact (tagged_value ι W V _).2
  ext y x
  simp

def degree (I : Finset (Fin n)) (p : Fin n) : ℕ := if p ∈ I then 1 else 0

theorem sum_degree (I : Finset (Fin n)) : ∑ p, degree I p = I.card := by
  simp [degree]

theorem slots_hom (hd : Disjoint A B) (h : Fin n → E) (p : Fin n) (y x : T) :
    BiHom (degree A p) (degree B p) (slots ι A B G h p y x) := by
  rw [slots, degree, degree]
  by_cases ha : p ∈ A
  · rw [ite_eq_left ha,ite_eq_right (Finset.disjoint_left.mp hd ha),ite_eq_left ha]
    exact (tagged_hom ι _ y x).1
  · by_cases hb : p ∈ B
    · rw [ite_eq_right ha,ite_eq_left hb,ite_eq_right ha,ite_eq_left hb]
      exact (tagged_hom ι _ y x).2
    · rw [ite_eq_right ha,ite_eq_right hb,ite_eq_right ha,ite_eq_right hb]
      exact BiHom.const _

variable [DecidableEq R]

theorem slots_diff (hd : Disjoint A B) (h : Fin n → E) (p : Fin n) (a : Entry T R) :
    (slots ι A B G h p).map (pderiv (.inl a)) =
      (if p ∈ A then (unitSlot ι a (h p)).map C else 0) ∧
    (slots ι A B G h p).map (pderiv (.inr a)) =
      (if p ∈ B then (unitSlot ι a (h p)).map C else 0) := by
  by_cases ha : p ∈ A
  · have hb := Finset.disjoint_left.mp hd ha
    simp only [slots, ite_eq_left ha, ite_eq_right hb]
    exact ⟨(tagged_diff ι a _).1,(tagged_diff ι a _).2.2.1⟩
  · by_cases hb : p ∈ B
    · simp only [slots, ite_eq_right ha, ite_eq_left hb]
      exact ⟨(tagged_diff ι a _).2.2.2,(tagged_diff ι a _).2.1⟩
    · constructor <;> ext x y : 2 <;> simp [slots,ha,hb]

theorem left_after_right (hd : Disjoint A B) (h : Fin n → E) {t : Fin n} (ht : t ∈ B)
    (b a : Entry T R) (p : Fin n) :
    (update (slots ι A B G h) t ((unitSlot ι b (h t)).map C) p).map (pderiv (.inl a)) =
      if p ∈ A then (unitSlot ι a (h p)).map C else 0 := by
  by_cases hpt : p = t
  · subst p
    rw [update_self, ite_eq_right (Finset.disjoint_left.mp hd.symm ht)]
    ext x y : 2
    simp
  · rw [update_of_ne hpt]
    exact (slots_diff ι A B G hd h p a).1

end

end QuantumSwitch.Paper.Lower.Pattern
