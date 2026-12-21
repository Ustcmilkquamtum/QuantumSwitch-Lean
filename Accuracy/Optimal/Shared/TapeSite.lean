import Accuracy.Optimal.Shared.TapeBand

/-! # How a one-site generator acts in the tape decomposition -/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
open Lower Lower.Frame Moments ColumnSite

variable {k q : ℕ}

theorem mask_witness {s t : Mask q} (h : s ≠ t) (p : Cell k s) (z : Cell k t) :
    ∃ i, (inject s p i).isSome ≠ (inject t z i).isSome := by
  by_contra! he
  apply h
  rw [← support_inject s p,← support_inject t z]
  ext i
  rw [mem_support,mem_support,he i]

theorem equal_elsewhere (s : Mask q) (p z : Cell k s) (i : Fin s.card) :
    (∀ t, t ≠ inside s i → inject s p t = inject s z t) ↔
      (∀ j, j ≠ i → p.1 j = z.1 j) ∧ (∀ j, j ≠ i → p.2 j = z.2 j) := by
  constructor
  · intro h
    have he (j : Fin s.card) (hj : j ≠ i) := h (inside s j) ((inside s).injective.ne hj)
    simp only [inject_inside,Option.some.injEq,Prod.mk.injEq] at he
    exact ⟨fun j hj => (he j hj).2.1,
      fun j hj => Prod.ext (he j hj).1 (he j hj).2.2⟩
  · rintro ⟨h₁,h₂⟩ t ht
    by_cases hs : t ∈ s
    · obtain ⟨j,rfl⟩ := exists_inside hs
      have hj : j ≠ i := fun h => ht (congrArg (inside s) h)
      rw [inject_inside,inject_inside,h₁ j hj,h₂ j hj]
    · rw [inject_none p hs,inject_none z hs]

def factor (A : CMatrix (Fin k)) (M : CMatrix (Data k)) : CMatrix (Release k) :=
  Matrix.of fun u v => match u,v with
    | some (b,x,i),some (d,y,j) => A x y * M (b,i) (d,j)
    | _,_ => 0

theorem factor_inactive (A : CMatrix (Fin k)) (M : CMatrix (Data k)) (u v : Release k)
    (h : u.isSome ≠ v.isSome) : factor A M u v = 0 := by
  cases u <;> cases v <;> simp_all [factor]

theorem factor_entry (A : CMatrix (Fin k)) (M : CMatrix (Data k))
    (s : Mask q) (p z : Cell k s) (i : Fin s.card) :
    atSite (inside s i) (factor A M) (inject s p) (inject s z) =
      oneSite i A M p z := by
  rw [atSite_entry,inject_inside,inject_inside,oneSite,
    Matrix.kroneckerMap_apply,atSite_entry,atSite_entry]
  simp only [equal_elsewhere,ite_and]
  split_ifs <;> simp [factor]

theorem factor_band (A : CMatrix (Fin k)) (M : CMatrix (Data k)) :
    collectiveOp q (factor A M) =
      band fun s : Mask q => ∑ i : Fin s.card, oneSite i A M := by
  refine band_ext _ (fun s p z => ?_) (fun s t h p z => ?_)
  · rw [collectiveOp,Matrix.sum_apply,Matrix.sum_apply,
      ← Finset.sum_subset (Finset.subset_univ s),← sum_inside]
    · exact Finset.sum_congr rfl fun i _ => factor_entry A M s p z i
    · intro i _ hi
      rw [atSite_entry,inject_none p hi,inject_none z hi]
      exact zero_mul _
  · obtain ⟨i,hi⟩ := mask_witness h p z
    rw [collectiveOp,Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [atSite_entry]
    by_cases hij : i = j
    · subst j
      rw [factor_inactive A M _ _ hi,zero_mul]
    · have he : ¬ ∀ a, a ≠ j → inject s p a = inject t z a :=
        fun e => hi (congrArg Option.isSome (e i hij))
      rw [ite_eq_right he,mul_zero]

end QuantumSwitch.Accuracy.Optimal.Shared.TapeLayout
