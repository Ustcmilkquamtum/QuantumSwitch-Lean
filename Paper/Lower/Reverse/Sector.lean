import Paper.Lower.Reverse.Record
import Paper.Lower.Reverse.Tests

/-!
# The fresh-suffix subspace survives earlier tests and changes to the stored input
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

open QIT Matrix

variable {n : ℕ} {T X L : Register}
  {c : Comb T X (L.tensor T) n} {p s : Fin n}
  {D D' : Family T (T × T) n → Prop} {v : Output c} {b : Base T (T × T) n}

def slice (c : Comb T X (L.tensor T) n) (D : Family T (T × T) n → Prop) :
    Submodule ℂ (Output c) :=
  Submodule.span ℂ {z | ∃ A, D A ∧ ∃ r x, z = pack c (atom c A r x)}

theorem pack_mem {u : History c} (h : u ∈ sector c T D) :
    pack c u ∈ slice c D := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,hA,r,x,rfl⟩ := hx
    exact Submodule.subset_span ⟨A,hA,r,x,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

theorem slice_mono (h : ∀ A, D A → D' A) : slice c D ≤ slice c D' := by
  apply Submodule.span_mono
  rintro v ⟨A,hA,r,x,rfl⟩
  exact ⟨A,h A hA,r,x,rfl⟩

theorem map_mem (F : Module.End ℂ (Output c)) (hv : v ∈ slice c D)
    (hF : ∀ A, D A → ∀ r x, F (pack c (atom c A r x)) ∈ slice c D') :
    F v ∈ slice c D' := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,hA,r,x,rfl⟩ := hx
    exact hF A hA r x
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul z _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

theorem ref_mem (a d : T) (hv : v ∈ slice c D) :
    cell ref a d v ∈ slice c D := by
  refine map_mem _ hv fun A hA r x => ?_
  rw [ref_atom]
  split
  · exact Submodule.subset_span ⟨A,hA,a,x,rfl⟩
  · exact Submodule.zero_mem _

theorem stored_mem (a d : T) (hv : v ∈ slice c D)
    (h : ∀ A, D A → D (update A s (storeCell a d (A s)))) :
    cell (stored s) a d v ∈ slice c D := by
  refine map_mem _ hv fun A hA r x => ?_
  rw [stored_atom]
  exact Submodule.subset_span ⟨_,h A hA,r,x,rfl⟩

theorem P_mem (hv : v ∈ slice c D)
    (h : ∀ A, D A → ∀ a d, D (update A s (storeCell a d (A s)))) :
    P s v ∈ slice c D := by
  rw [P, link_eq]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun d _ => ref_mem a d (stored_mem a d hv fun A hA => h A hA a d))

theorem half_before (a d : T) (hs : s < p) (hv : v ∈ slice c (b.before p.val)) :
    cell (half s) a d v ∈ slice c (b.before p.val) := by
  refine map_mem _ hv fun A hA r x => ?_
  rw [half_atom]
  refine Submodule.subset_span ⟨_,?_,r,x,rfl⟩
  intro j hj
  rw [update_of_ne (ne_of_gt (lt_of_lt_of_le hs hj)), hA j hj]

theorem P_before (hs : s < p) (hv : v ∈ slice c (b.before p.val)) :
    P s v ∈ slice c (b.before p.val) := by
  refine P_mem hv fun A hA a d j hj => ?_
  rw [update_of_ne (ne_of_gt (lt_of_lt_of_le hs hj)), hA j hj]

theorem slice_released (hp : b.family p = replaced T) :
    slice c (b.before p.val) ≤ slice c (released b p) :=
  slice_mono fun _ => released_of_before hp

theorem P_released (hv : v ∈ slice c (released b p)) :
    P p v ∈ slice c (released b p) := by
  refine P_mem hv ?_
  rintro A ⟨hA,C,hC⟩ a d
  constructor
  · intro j hj
    rw [update_of_ne (show j ≠ p by omega), hA j hj]
  · rw [update_self, hC, storeCell_emit]
    exact ⟨_,rfl⟩

theorem stored_released (a d : T) (hs : s < p) (hv : v ∈ slice c (released b p)) :
    cell (stored s) a d v ∈ slice c (released b p) := by
  refine stored_mem a d hv ?_
  rintro A ⟨hA,C,hC⟩
  constructor
  · intro j hj
    rw [update_of_ne (show j ≠ s by omega), hA j hj]
  · rw [update_of_ne (ne_of_gt hs)]
    exact ⟨C,hC⟩

end

end QuantumSwitch.Paper.Lower.Reverse
