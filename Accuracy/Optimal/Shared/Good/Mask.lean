import Accuracy.Optimal.Shared.TapeCut

/-! # Occupations on the full tape and its occupied subwords -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

def localSet (s t : Mask q) : Finset (Fin s.card) :=
  Finset.univ.filter fun i => inside s i ∈ t

def fullSet (s : Mask q) (u : Finset (Fin s.card)) := u.image (inside s)

@[simp] theorem local_full (s : Mask q) (u : Finset (Fin s.card)) :
    localSet s (fullSet s u) = u := by
  ext i
  simp [localSet,fullSet]

@[simp] theorem full_card (s : Mask q) (u : Finset (Fin s.card)) :
    (fullSet s u).card = u.card :=
  Finset.card_image_of_injective _ (inside s).injective

theorem full_subset (s : Mask q) (u : Finset (Fin s.card)) : fullSet s u ⊆ s := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact inside_mem _ _

theorem local_card {s t : Mask q} (h : t ⊆ s) : (localSet s t).card = t.card := by
  rw [← full_card]
  congr 1
  ext i
  simp only [fullSet,Finset.mem_image,localSet,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact hj
  · intro hi
    obtain ⟨j,rfl⟩ := exists_inside (h hi)
    exact ⟨j,hi,rfl⟩

def selected (s t : Mask q) (A : CMatrix (Fin k)) : CMatrix (Cell k s) :=
  if t ⊆ s then masked (localSet s t) A ⊗ₖ (1 : CMatrix (Words s.card (Data k))) else 0

theorem masked_band (t : Mask q) (A : CMatrix (Fin k)) :
    masked t (factor A 1) = band fun s => selected s t A := by
  refine band_ext _ (fun s p z => ?_) (fun s u h p z => ?_)
  · rw [masked,Words.tensor_entry,selected]
    by_cases hs : t ⊆ s
    · rw [ite_eq_left hs,← Finset.prod_mul_prod_compl s,← prod_inside,← prod_outside,
        Matrix.kroneckerMap_apply,masked,Words.tensor_entry,
        ← power_one (T := Data k),power,Words.tensor_entry,← Finset.prod_mul_distrib]
      have he (i : Fin (q-s.card)) : outside s i ∉ t :=
        fun h => outside_notMem s i (hs h)
      simp only [he,ite_false,inject_none _ (outside_notMem _ _),Matrix.one_apply_eq,
        Finset.prod_const_one,mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hon : i ∈ localSet s t ↔ inside s i ∈ t := by simp [localSet]
      rw [inject_inside,inject_inside]
      by_cases hi : inside s i ∈ t
      · rw [ite_eq_left hi,ite_eq_left (hon.mpr hi)]
        rfl
      rw [ite_eq_right hi,ite_eq_right (mt hon.mp hi)]
      simp only [Matrix.one_apply,Option.some.injEq,Prod.mk.injEq,Prod.ext_iff (x := p.2 i)]
      split_ifs <;> simp_all
    · rw [ite_eq_right hs]
      obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp hs
      rw [Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_left hi,inject_none p hin,inject_none z hin]
      rfl
  · obtain ⟨i,hi⟩ := mask_witness h p z
    rw [masked,Words.tensor_entry]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split
    · exact factor_inactive _ _ _ _ hi
    rw [Matrix.one_apply,ite_eq_right (fun he => hi (congrArg Option.isSome he))]

end QuantumSwitch.Accuracy.Optimal.Shared.Good
