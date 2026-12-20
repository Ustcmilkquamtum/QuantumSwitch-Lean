import Accuracy.Allocation.Physical.Selected

/-!
# A nonnegative expansion over named query slots

Induction keeps only the terms with zero or one occurrence. It is valid
for matrix-valued tests of the output Choi matrix and for any adaptive
ordering of the named slots.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder

theorem single_chance {N : ℕ} (hN : 0 < N) :
    1 ≤ 4 * (N:ℝ) * ((1/(N:ℝ)) * (1-1/(N:ℝ))^(N-1)) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hb (m : ℕ) (hm : 2*m ≤ N) : 1/2 ≤ (1-1/(N:ℝ))^m := by
    have hc : (2:ℝ) * m ≤ N := by exact_mod_cast hm
    have hd : (-2:ℝ) ≤ -(1 / (N:ℝ)) := by
      rw [le_neg,div_le_iff₀ (by positivity)]
      linarith
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow hd m)
    field_simp
    linarith
  rw [show N-1 = (N-1)/2 + N/2 by omega,pow_add]
  have hf := mul_le_mul (hb ((N-1)/2) (by omega)) (hb (N/2) (by omega)) (by norm_num)
    (by linarith [hb ((N-1)/2) (by omega)])
  rw [← mul_assoc,show 4*(N:ℝ)*(1/(N:ℝ)) = 4 by field_simp]
  linarith

namespace Events

variable {N : ℕ} {X : Register} {U : Type} (f : (Fin N → U) → CMatrix X)
    (I D B : U) (t : ℝ)

def family (S E : Finset (Fin N)) (j : Fin N) : U :=
  if j ∈ S then B else if j ∈ E then D else I

def Blend : Prop :=
  ∀ (a : Fin N → U) (i : Fin N),
    f (Function.update a i B) =
      (1-t) • f (Function.update a i I) + t • f (Function.update a i D)

variable {f I D B t} (hf : Blend f I D B t)
    (ht : t ∈ Set.Icc 0 1) (hp : ∀ a, 0 ≤ f a)

include hf in
theorem split {S E : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) (he : i ∉ E) :
    f (family I D B (insert i S) E) =
      (1-t) • f (family I D B S E) + t • f (family I D B S (insert i E)) := by
  have hm : Function.update (family I D B S E) i B = family I D B (insert i S) E := by
    funext j
    by_cases h : j = i <;> simp [h, family]
  have h₀ : Function.update (family I D B S E) i I = family I D B S E := by
    funext j
    by_cases h : j = i <;> simp [h,family,hi,he]
  have h₁ : Function.update (family I D B S E) i D = family I D B S (insert i E) := by
    funext j
    by_cases h : j = i <;> simp [h, family,hi]
  simpa only [hm,h₀,h₁] using hf (family I D B S E) i

include hf ht hp in
theorem no_hit (S E : Finset (Fin N)) (he : Disjoint S E) :
    (1-t)^S.card • f (family I D B ∅ E) ≤ f (family I D B S E) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hne,hse⟩ := Finset.disjoint_insert_left.mp he
    rw [split hf hi hne, Finset.card_insert_of_notMem hi,pow_succ',mul_smul]
    exact le_add_of_le_of_nonneg (smul_le_smul_of_nonneg_left (ih hse) (sub_nonneg.mpr ht.2))
      (smul_nonneg ht.1 (hp _))

include hf ht hp in
theorem one_hit (S : Finset (Fin N)) :
    (t*(1-t)^(S.card-1)) • (∑ i ∈ S, f (family I D B ∅ {i})) ≤
      f (family I D B S ∅) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,smul_zero] using hp (family I D B ∅ ∅)
  | @insert i S hi ih =>
    have hn := no_hit hf ht hp S {i} (Finset.disjoint_singleton_right.mpr hi)
    rw [split hf hi (Finset.notMem_empty i),Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel,Finset.sum_insert hi,smul_add,add_comm]
    apply add_le_add
    · by_cases hs : S = ∅
      · simp only [hs,Finset.sum_empty,smul_zero]
        exact smul_nonneg (sub_nonneg.mpr ht.2) (hp _)
      have hx : t*(1-t)^S.card = (1-t)*(t*(1-t)^(S.card-1)) := by
        have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        rw [← mul_assoc,mul_comm (1-t) t,mul_assoc,← pow_succ',Nat.sub_add_cancel h]
      rw [hx,mul_smul]
      exact smul_le_smul_of_nonneg_left ih (sub_nonneg.mpr ht.2)
    · rw [mul_smul]
      exact smul_le_smul_of_nonneg_left hn ht.1

end Events
end QuantumSwitch.Accuracy.Allocation.Physical
