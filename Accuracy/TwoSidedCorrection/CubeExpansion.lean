import Accuracy.TwoSidedCorrection.CubeMerge
import Mathlib.Data.Fintype.EquivFin

/-!
# Third tensor power, the commutant as six permutations

The distinct-column argument is valid for every d ≥ 3. No use is made of
an inverse Gram matrix to obtain the spanning statement.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tensor3 ι}

private theorem fresh (hd : 3 ≤ Fintype.card ι) (a b : ι) :
    ∃ c : ι, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have hsub : (univ : Finset ι) ⊆ {a,b} := by
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp [h i hi]
  have hc := card_le_card hsub
  rw [card_univ] at hc
  have hu := card_insert_le a ({b} : Finset ι)
  rw [card_singleton] at hu
  omega

theorem CubeSymmetry.move_distinct (ht : CubeSymmetry T) {x y z : ι}
    (hv : ZeroColumn T x y z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ZeroColumn T a b c := by
  let p := Equiv.swap x a
  have hpx : p x = a := Equiv.swap_apply_left _ _
  have hay : a ≠ p y := hpx ▸ p.injective.ne hxy
  have haz : a ≠ p z := hpx ▸ p.injective.ne hxz
  have h₁ := ht.permute_zero hv p
  rw [hpx] at h₁
  let q := Equiv.swap (p y) b
  have hqa : q a = a := Equiv.swap_apply_of_ne_of_ne hay hab
  have hqy : q (p y) = b := Equiv.swap_apply_left _ _
  have hazz : a ≠ q (p z) := by simpa only [hqa] using q.injective.ne haz
  have hbzz : b ≠ q (p z) := by simpa only [hqy] using q.injective.ne (p.injective.ne hyz)
  have h₂ := ht.permute_zero h₁ q
  rw [hqa, hqy] at h₂
  have h₃ := ht.permute_zero h₂ (Equiv.swap (q (p z)) c)
  rwa [Equiv.swap_apply_of_ne_of_ne hazz hac, Equiv.swap_apply_of_ne_of_ne hbzz hbc,
    Equiv.swap_apply_left] at h₃

theorem CubeSymmetry.all_columns (ht : CubeSymmetry T) (hd : 3 ≤ Fintype.card ι)
    {x y z : ι} (hv : ZeroColumn T x y z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a b c : ι) : ZeroColumn T a b c := by
  have all₃ {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ZeroColumn T i j k :=
    ht.move_distinct hv hxy hxz hyz hij hik hjk
  have first (i j : ι) (hij : i ≠ j) : ZeroColumn T i i j := by
    obtain ⟨k,hki,hkj⟩ := fresh hd i j
    simpa [mergeLabel, hki.symm, hkj.symm] using
      ht.merge_zero (all₃ hki.symm hij hkj) hki.symm
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      obtain ⟨k,hka,_⟩ := fresh hd a a
      simpa [mergeLabel, hka.symm] using ht.merge_zero (first a k hka.symm) hka.symm
    · exact first a c hac
  obtain ⟨k,hka,hkb⟩ := fresh hd a b
  have h₃ := all₃ hab hka.symm hkb.symm
  by_cases hac : a = c
  · subst c
    simpa [mergeLabel, hka.symm, hkb.symm] using ht.merge_zero h₃ hka.symm
  by_cases hbc : b = c
  · subst c
    simpa [mergeLabel, hka.symm, hkb.symm] using ht.merge_zero h₃ hkb.symm
  exact all₃ hab hac hbc

/-- The commutant conclusion used immediately below (90). -/
theorem CubeSymmetry.expansion (ht : CubeSymmetry T) (hd : 3 ≤ Fintype.card ι) :
    ∃ a b : Fin 3 → ℂ, T = model a b := by
  have he : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let x : ι := Classical.choice he
  obtain ⟨y,hy,_⟩ := fresh hd x x
  obtain ⟨z,hz,hz'⟩ := fresh hd x y
  let a := evenCoeffs T x y z
  let b := oddCoeffs T x y z
  let S : Tensor3 ι := fun i j k u v w => T i j k u v w - model a b i j k u v w
  have hs : CubeSymmetry S := ht.sub (model_symmetry _ _)
  have hv : ZeroColumn S x y z := by
    intro i j k
    exact sub_eq_zero.mpr (ht.distinct_column hy.symm hz.symm hz'.symm i j k)
  refine ⟨a,b,?_⟩
  funext i j k u v w
  exact sub_eq_zero.mp (hs.all_columns hd hv hy.symm hz.symm hz'.symm u v w i j k)

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
