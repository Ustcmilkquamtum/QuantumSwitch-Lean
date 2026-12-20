import Accuracy.TwoSidedCorrection.CubeSymmetry
import Mathlib.Tactic.Abel

/-!
# Transport and merging of zero columns

For an involutive swap S, the unitary ((1+i)I+(1−i)S)/2 mixes its two
labels. On rows missing the second label, exactly one summand survives
in the commutation relation. This merges all occurrences of that label.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix Finset Complex

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tensor3 ι}

def permute (p : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun i j => if i = p j then 1 else 0

theorem permute_unitary (p : Equiv.Perm ι) : (permute p)ᴴ * permute p = 1 := by
  ext i j
  simp [permute, Matrix.mul_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]

theorem CubeSymmetry.permute_zero (ht : CubeSymmetry T) {x y z : ι}
    (hv : ZeroColumn T x y z) (p : Equiv.Perm ι) : ZeroColumn T (p x) (p y) (p z) := by
  intro a c e
  have hh := ht _ (permute_unitary p) a c e x y z
  unfold ZeroColumn at hv
  simpa [permute, hv, ite_mul, mul_ite, sum_ite_irrel] using hh

private def u : ℂ := (1 + I) / 2
private def v : ℂ := (1 - I) / 2

private theorem u_ne : u ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro h
  simpa using congrArg Complex.re h

private theorem v_ne : v ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro h
  simpa using congrArg Complex.re h

private theorem uu : u * u + v * v = 0 := by
  unfold u v
  ring_nf
  rw [I_sq]
  ring

private theorem uv : v * u + u * v = 1 := by
  unfold u v
  ring_nf
  rw [I_sq]
  ring

def mix (a b : ι) : Matrix ι ι ℂ := u • (1 : Matrix ι ι ℂ) + v • permute (Equiv.swap a b)

theorem mix_unitary (a b : ι) : (mix a b)ᴴ * mix a b = 1 := by
  let S := permute (Equiv.swap a b)
  have hs : Sᴴ = S := by
    ext i j
    have he : j = Equiv.swap a b i ↔ i = Equiv.swap a b j := by
      rw [← (Equiv.swap a b).injective.eq_iff, Equiv.swap_apply_self, eq_comm]
    simp [S, permute, he]
  have hss : S * S = 1 := by
    have h : Sᴴ * S = 1 := permute_unitary _
    rwa [hs] at h
  have hu : star u = v := by simp [u, v, sub_eq_add_neg]
  have hv : star v = u := by simp [u, v]
  change (u • (1 : Matrix ι ι ℂ) + v • S)ᴴ * (u • 1 + v • S) = 1
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hs, hu, hv,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hss, smul_add, smul_smul]
  calc
    _ = (v * u + u * v) • (1 : Matrix ι ι ℂ) + (u * u + v * v) • S := by
      rw [add_smul, add_smul]
      abel
    _ = _ := by rw [uv, uu, one_smul, zero_smul, add_zero]

def mergeLabel (a b x : ι) := if x = b then a else x

omit [Fintype ι] in
theorem merge_ne {a b : ι} (hab : a ≠ b) (x : ι) : mergeLabel a b x ≠ b := by
  unfold mergeLabel
  split <;> assumption

omit [Fintype ι] in
theorem mix_nonzero {a b : ι} (hab : a ≠ b) (x : ι) :
    mix a b (mergeLabel a b x) x ≠ 0 := by
  have huv : u + v = 1 := by unfold u v; ring
  by_cases hx : x = b
  · simp [mix, permute, mergeLabel, hx, hab, v_ne]
  by_cases hxa : x = a
  · simp [mix, permute, mergeLabel, hxa, hab, u_ne]
  simp [mix, permute, mergeLabel, hx, Equiv.swap_apply_of_ne_of_ne hxa hx, huv]

omit [Fintype ι] in
theorem mix_zero {a b x y : ι} (hy : y ≠ b) (hne : y ≠ mergeLabel a b x) :
    mix a b y x = 0 := by
  by_cases hx : x = b
  · simp [mergeLabel, hx] at hne
    simp [mix, permute, hx, hy, hne]
  simp [mergeLabel, hx] at hne
  by_cases hxa : x = a
  · subst x
    simp [mix, permute, hy, hne]
  simp [mix, permute, hne, Equiv.swap_apply_of_ne_of_ne hxa hx]

theorem CubeSymmetry.merge_zero (ht : CubeSymmetry T) {x y z : ι}
    (hv : ZeroColumn T x y z) {a b : ι} (hab : a ≠ b) :
    ZeroColumn T (mergeLabel a b x) (mergeLabel a b y) (mergeLabel a b z) := by
  intro d e f
  by_contra hne
  have hrows := (ht.support hne b).mpr ⟨merge_ne hab _, merge_ne hab _, merge_ne hab _⟩
  have hh := ht _ (mix_unitary a b) d e f x y z
  unfold ZeroColumn at hv
  simp only [hv, mul_zero, sum_const_zero] at hh
  let M := mix a b
  let m := mergeLabel a b
  let C := T d e f (m x) (m y) (m z) * (M (m x) x * M (m y) y * M (m z) z)
  have hterm (i j k : ι) : T d e f i j k * (M i x * M j y * M k z) =
      if i = m x ∧ j = m y ∧ k = m z then C else 0 := by
    by_cases hh' : i = m x ∧ j = m y ∧ k = m z
    · simp [hh'.1, hh'.2.1, hh'.2.2, C]
    simp only [hh', ↓reduceIte]
    by_cases hT : T d e f i j k = 0
    · rw [hT, zero_mul]
    obtain ⟨hi,hj,hk⟩ := (ht.support hT b).mp hrows
    by_cases h₁ : i = m x
    · by_cases h₂ : j = m y
      · have h₃ : k ≠ m z := fun h => hh' ⟨h₁,h₂,h⟩
        rw [show M k z = 0 from mix_zero hk h₃, mul_zero, mul_zero]
      · rw [show M j y = 0 from mix_zero hj h₂, mul_zero, zero_mul, mul_zero]
    · rw [show M i x = 0 from mix_zero hi h₁, zero_mul, zero_mul, mul_zero]
  have hC : C = 0 := by
    change ∑ i, ∑ j, ∑ k, T d e f i j k * (M i x * M j y * M k z) = 0 at hh
    simpa [hterm, ite_and, sum_ite_irrel] using hh
  exact (mul_ne_zero hne (mul_ne_zero (mul_ne_zero (mix_nonzero hab x) (mix_nonzero hab y))
    (mix_nonzero hab z))) hC

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
