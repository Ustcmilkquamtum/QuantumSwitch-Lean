import Accuracy.Lower.Encoded.TapLabels

/-! # The two isometries used to extract a tunable two-outcome instrument -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped ComplexConjugate

structure Tap (P : Probability) (k : ℕ) (X H : Type) where
  split : X ≃ H × Fin k
  flip : H ≃ H
  amount : H → ℝ
  valid : ∀ h, amount h ∈ Set.Icc 0 P.p

namespace Tap

variable {P : Probability} {k : ℕ} {X H : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (T : Tap P k X H)

def column (z : H × Fin k) (u : Label → ℂ) (y : Code k × H) :=
  if y.1.2 = z.2 then (if y.2 = z.1 then u y.1.1 else 0) else 0

omit [Fintype H] in
theorem column_gram_aux (z w : H × Fin k) (u v : Label → ℂ) (L : Label) (i : Fin k) (g : H) :
    conj (column z u ((L,i),g)) * column w v ((L,i),g) =
      if i = z.2 then (if g = z.1 then conj (u L) * column w v ((L,i),g) else 0) else 0 := by
  by_cases hi : i = z.2 <;> by_cases hg : g = z.1 <;> simp [column,hi,hg]

theorem column_gram (z w : H × Fin k) (u v : Label → ℂ) :
    ∑ y, conj (column z u y) * column w v y =
      if z = w then ∑ L, conj (u L) * v L else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [column_gram_aux,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const_zero]
  by_cases hi : z.2 = w.2 <;> by_cases hg : z.1 = w.1 <;>
    simp [column,hi,hg,Prod.ext_iff]

def route (b : Bool) : H ≃ H := if b then T.flip else Equiv.refl H

def origin (b : Bool) : X ≃ H × Fin k :=
  T.split.trans (Equiv.prodCongr (T.route b).symm (Equiv.refl _))

def prepare (hp : 0 < P.p) : ReferenceIsometry X (Code k × H) where
  matrix := Matrix.of fun y x => column (T.split x) (initial P (T.amount (T.split x).1)) y
  isometry := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      ← starRingEnd_apply,column_gram,Equiv.apply_eq_iff_eq,Matrix.one_apply]
    by_cases h : x = y
    · subst y
      simp [norm_initial hp (T.valid _)]
    · simp [h]

def receive (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (l : Bit) :
    ReferenceIsometry (Bool × X) (Code k × H) where
  matrix := Matrix.of fun y x =>
    let z := T.origin x.1 x.2
    column z (terminal P l (T.amount z.1) x.1) y
  isometry := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      ← starRingEnd_apply,column_gram,Matrix.one_apply,Prod.mk.injEq]
    by_cases he : T.origin a x = T.origin b y
    · rw [ite_eq_left he,he,norm_terminal hp hp' (T.valid _)]
      by_cases hab : a = b
      · subst b
        rw [(T.origin a).injective he]
        simp
      · simp [hab]
    · rw [ite_eq_right he,ite_eq_right]
      rintro ⟨rfl,rfl⟩
      exact he rfl

end Tap
end QuantumSwitch.Accuracy.Lower.Rare.Encoded
