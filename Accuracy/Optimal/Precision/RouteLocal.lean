import Accuracy.Optimal.Precision.RouteBatch
import Accuracy.Optimal.Precision.Instrument

/-!
# Incoherence on a successful test

The unframed visible group equals the private group after recovering the
ordinary A rotation. Consequently every test matrix unit between distinct
groups has zero pullback, even with arbitrary live memory.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
set_option synthInstance.maxSize 512

theorem testA_recover (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (a : Tag K) (δ : ℂ) (U : Face k) (c d : Bit) (p q : Pair k) :
    (testA G C a δ *ᵥ rotated G U c p) (d,q) =
      if d = c then δ * (C (angle a c) * U.valᴴ) q p else 0 := by
  rw [testA, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply,
    smul_eq_mul, groups_vec]
  simp only [rotated_recover]
  by_cases h : d = c <;> simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,h]

namespace Route

variable {X Y M N : Register} (W : Route k K X Y M N)

def Aligned (G : Geometry k) : Prop :=
  ∀ (U : Face k) (c d : Bit) (p q : Pair k) (m : M) (n : N), d ≠ c →
    ∑ e : Raw k, W.collect (some (d,q),n) (e,m) * left (rotated G U c p) e = 0

/-- Any retained success label can have its own prior history.
All omitted and helper branches are routed to the absent release. -/
def TestBranch (G : Geometry k) : Prop :=
  ∀ m : M, ∀ n : N, ∃ (C : Fin K → CMatrix (Pair k)) (a : Tag K) (δ : ℂ),
    ∀ (r : Record k) (e : Record k),
      W.collect (some r,n) (.inl e,m) = testA G C a δ r e

theorem aligned_of_branch {G : Geometry k} (h : W.TestBranch G) : W.Aligned G := by
  intro U c d p q m n hd
  obtain ⟨C,a,δ,he⟩ := h m n
  rw [Fintype.sum_sum_type]
  simp only [left, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, he]
  change (testA G C a δ *ᵥ rotated G U c p) (d,q) = 0
  rw [testA_recover, ite_eq_right hd]

theorem aligned_term {G : Geometry k} (O : Angles k K) (h : W.Aligned G)
    (u : Code k K) (a : Tag K) (s : Fin 4) (c d : Bit) (i : Fin k)
    (q : Pair k) (m : M) (n : N) (hd : d ≠ c) :
    (∑ e, W.collect (some (d,q),n) (e,m) * coreA G O 1 e (a,s,c,i) u) = 0 := by
  rcases u with ⟨b,r,t,j⟩
  have hr : r = 0 ∨ r = 1 := (show ∀ b : Bit, b = 0 ∨ b = 1 from by decide) r
  rcases hr with rfl | rfl
  · simp only [coreA_0, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    by_cases ht : t = c
    · subst t
      simp only [show ∀ (z l u v : ℂ), z * (l * (u * v)) = (l * u) * (z*v) from
        fun _ _ _ _ => by ring, ← Finset.mul_sum, h _ c d _ _ m n hd, mul_zero]
    · simp [axis,embed,column,Ne.symm ht]
  · simp only [coreA_1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    by_cases ht : t = c
    · subst t
      simp only [show ∀ (z l u v : ℂ), z * (l * (u * v)) = (l * u) * (z*v) from
        fun _ _ _ _ => by ring, ← Finset.mul_sum, h _ c d _ _ m n hd, mul_zero]
    · simp [axis,embed,column,Ne.symm ht]

theorem aligned_pre {G : Geometry k} (O : Angles k K) (h : W.Aligned G)
    (a : Tag K) (s : Fin 4) (c d : Bit) (i : Fin k) (q : Pair k)
    (n : N) (x : X) (hd : d ≠ c) :
    W.openA G O 1 (some (d,q),(a,s,n),c,i) x = 0 := by
  rw [openA_entry]
  simp only [W.aligned_term O h _ _ _ c d _ _ _ _ hd, zero_mul, Finset.sum_const_zero]

theorem incoherent {G : Geometry k} (O : Angles k K) (h : W.Aligned G) :
    (W.slot G O).Incoherent := by
  intro p q x y
  apply Finset.sum_eq_zero
  rintro ⟨⟨a,s,n⟩,c,i⟩ _
  by_cases hc : 0 = c
  · subst c
    change _ * W.openA G O 1 (some (1,q),(a,s,n),0,i) y = 0
    rw [W.aligned_pre O h _ _ 0 1 _ _ _ _ (by decide),mul_zero]
  · change conj (W.openA G O 1 (some (0,p),(a,s,n),c,i) x) * _ = 0
    rw [W.aligned_pre O h _ _ c 0 _ _ _ _ hc,map_zero,zero_mul]

theorem local_bound (h : W.Ready) {G : Geometry k} (O : Angles k K)
    (ha : W.Aligned G) {z : ℝ} (hz : Bound (z^2) (metric G)) :
    (W.slot G O).Local 1 z where
  fresh := W.batch_fresh h G O
  metric := by simpa using W.batch_cross h O hz
  test := W.incoherent O ha

end Route

end QuantumSwitch.Accuracy.Optimal.Precision
