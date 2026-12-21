import Accuracy.Optimal.Moderate.Release

/-!
# Commuting old symmetric projections across later submissions
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  [DecidableEq (Space C (Private k) (Fin k))]
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

variable {I : Finset (Fin n)} {G : Type}

omit [NeZero k] in
theorem shuffle_fix (whole : Bool) (g : Perm I) (hs : s ∉ I) (x : Pairs n k) :
    shuffle whole (Perm.ofSubtype g) x s = x s := by
  simp [shuffle,Perm.ofSubtype_apply_of_not_mem g hs]

omit [NeZero k] in
theorem shuffle_update (whole : Bool) (g : Perm I) (hs : s ∉ I)
    (x : Pairs n k) (e : Pair k) :
    shuffle whole (Perm.ofSubtype g) (update x s e) =
      update (shuffle whole (Perm.ofSubtype g) x) s e := by
  funext i
  by_cases h : i = s
  · subst i
    rw [shuffle_fix whole g hs,update_self,update_self]
  have he : Perm.ofSubtype g i ≠ s := by
    exact fun h' => h ((Perm.ofSubtype g).injective (h'.trans (Perm.ofSubtype_apply_of_not_mem g hs).symm))
  simp [shuffle,update_of_ne h,update_of_ne he]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
   [Fintype G] [DecidableEq G]

omit [NeZero k] in
theorem entry_avg (whole : Bool) (I : Finset (Fin n)) (u : Table n k (A × G))
    (x : Pairs n k) (a : A) :
    entry (averaging whole I u) x a = (Fintype.card (Perm I) : ℂ)⁻¹ •
      ∑ g : Perm I, entry u (shuffle whole (Perm.ofSubtype g) x) a := by
  funext z
  simp only [entry,avg_eval,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

omit [NeZero k] in
theorem stageX_avg (whole : Bool) (hs : s ∉ I) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Table n k (A × G)) :
    averaging whole I (stageX s M u) = stageX s M (averaging whole I u) := by
  funext ⟨x,a,z⟩
  simp only [avg_eval,stageX,shuffle_fix whole _ hs,shuffle_update whole _ hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {u : Batch C A}

omit [NeZero k] in
theorem Before.avg (hu : Before b s u) (whole : Bool) (I : Finset (Fin n)) :
    Before b s (averaging whole I u) := by
  intro x a
  rw [entry_avg]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun _ _ => hu _ _))

theorem release_avg (whole : Bool) (hs : s ∉ I) (D : Geometry k) (d : Bit) (u : Batch C A) :
    averaging whole I (release C s D d u) = release C s D d (averaging whole I u) := by
  funext ⟨x,a,z⟩
  change entry (averaging whole I _) x a z = entry (release _ _ _ _ _) x a z
  simp only [entry_avg,release_entry,shuffle_fix whole _ hs,shuffle_update whole _ hs,
    map_smul,map_sum]


end QuantumSwitch.Accuracy.Optimal.Moderate
