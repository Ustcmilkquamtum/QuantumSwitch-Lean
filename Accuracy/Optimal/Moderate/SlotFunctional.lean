import Accuracy.Lower.Frame.RecordOp

/-!
# A linear functional for a single slot

For two arbitrary past vectors the overlap after replacing the current
query factors through the one-slot Gram matrix. For identical past
vectors the functional is positive on all squares.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {T X Y : Register} {n : ℕ} {E R : Type}
  [Fintype E] [Nonempty E] [Fintype R] [DecidableEq R]
  {C : Comb T X Y n} {b : Base T E n} {s : Fin n}
  {u v : Space C E R → ℂ}

theorem replace_ordinary (hu : u ∈ sector C R (b.before s.val)) :
    replaceMap C R b s (b.family s) u = u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨A,hA,r,x,rfl⟩
    rw [replaceMap_atom hA,← hA s le_rfl,update_eq_self]
  | zero => exact map_zero _
  | add _ _ _ _ hi hj => rw [map_add,hi,hj]
  | smul _ _ _ hi => rw [map_smul,hi]

theorem slot_pair (hu : u ∈ sector C R (b.before s.val))
    (hv : v ∈ sector C R (b.before s.val)) :
    ∃ L : CMatrix T →ₗ[ℂ] ℂ, ∀ F G : E → CMatrix T,
      overlap (replaceMap C R b s F u) (replaceMap C R b s G v) =
        L (innerStep F G) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨A,hA,r,x,rfl⟩
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨B,hB,t,y,rfl⟩
      obtain ⟨M,hM⟩ := gram_local C A B s (by
        intro j hj
        rw [hA j (le_of_lt hj),hB j (le_of_lt hj),b.iso])
      by_cases he : r = t
      · let L : CMatrix T →ₗ[ℂ] ℂ :=
          { toFun := fun D => M D x y
            map_add' := by intro i j; simp
            map_smul' := by intro z i; simp }
        refine ⟨L,fun F G => ?_⟩
        rw [replaceMap_atom hA,replaceMap_atom hB,atom_pair,ite_eq_left he,hM]
        rfl
      · refine ⟨0,fun F G => ?_⟩
        rw [replaceMap_atom hA,replaceMap_atom hB,atom_pair,ite_eq_right he]
        rfl
    | zero => exact ⟨0,by simp⟩
    | add _ _ _ _ hi hj =>
      obtain ⟨L,hL⟩ := hi
      obtain ⟨M,hM⟩ := hj
      exact ⟨L+M,fun F G => by rw [map_add,overlap_add_right,hL,hM]; rfl⟩
    | smul z _ _ hi =>
      obtain ⟨L,hL⟩ := hi
      exact ⟨z • L,fun F G => by rw [map_smul,overlap_smul_right,hL]; rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ hi hj =>
    obtain ⟨L,hL⟩ := hi
    obtain ⟨M,hM⟩ := hj
    exact ⟨L+M,fun F G => by rw [map_add,overlap_add_left,hL,hM]; rfl⟩
  | smul z _ _ hi =>
    obtain ⟨L,hL⟩ := hi
    exact ⟨conj z • L,fun F G => by rw [map_smul,overlap_smul_left,hL]; rfl⟩

theorem slot_values (hu : u ∈ sector C R (b.before s.val))
    (hv : v ∈ sector C R (b.before s.val)) :
    ∃ L : CMatrix T →ₗ[ℂ] ℂ, L 1 = overlap u v ∧
      (∀ M N : CMatrix E, overlap (recordOp C R s M u) (recordOp C R s N v) =
        L (innerStep (changeRecord M (b.family s)) (changeRecord N (b.family s)))) ∧
      (u = v → ∀ P : CMatrix T, 0 ≤ (L (Pᴴ * P)).re) := by
  obtain ⟨L,hL⟩ := slot_pair hu hv
  refine ⟨L,?_,?_,?_⟩
  · rw [← b.iso s,← hL,replace_ordinary hu,replace_ordinary hv]
  · intro M N
    rw [← hL,← recordOp_replace hu,← recordOp_replace hv,replace_ordinary hu,replace_ordinary hv]
  · rintro rfl P
    classical
    obtain ⟨e⟩ := ‹Nonempty E›
    let F := fun i : E => if i = e then P else 0
    have he : innerStep (T := T) F F = Pᴴ * P := by
      simp [innerStep,F,apply_ite Matrix.conjTranspose,ite_mul]
    rw [← he,← hL,overlap_self,Complex.ofReal_re]
    exact weight_nonneg _

end QuantumSwitch.Accuracy.Optimal.Moderate
