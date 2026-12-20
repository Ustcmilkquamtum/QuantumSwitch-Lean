import Accuracy.Allocation.Physical.OneHit

/-! # Complete-positive domination of the one-occurrence response -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder

variable {T : Register} {M N : ℕ} (c : SwitchCircuit T M N) (A : Channel T T)
  (hN : 0 < N)

abbrev CX (T : Register) := Register.tensor T.controlled T.controlled

def chooser (c : SwitchCircuit T M N) (A : Channel T T) (f : Fin N → Channel T T) :
    CMatrix (CX T) :=
  MatrixMap.choi (c.run (Sum.elim (fun _ => A.map) (fun j => (f j).map)))

theorem chooser_pos (f : Fin N → Channel T T) : 0 ≤ chooser c A f := by
  apply Matrix.PosSemidef.nonneg
  apply c.run_cp
  rintro (j|j)
  · exact A.completelyPositive
  · exact (f j).completelyPositive

def choiLinear (T : Register) : MatrixMap T.controlled T.controlled →ₗ[ℂ] CMatrix (CX T) where
  toFun := MatrixMap.choi
  map_add' := by intro _ _; ext; rfl
  map_smul' := by intro _ _; ext; rfl

theorem chooser_blend (D : Channel T T) :
    Events.Blend (chooser c A) (Channel.idChannel T) D (mixture (T := T) hN D) (1/(N:ℝ)) := by
  intro f i
  let F : Slots M N → MatrixMap T T := Sum.elim (fun _ => A.map) (fun j => (f j).map)
  have eq (B : Channel T T) : chooser c A (update f i B) =
      choiLinear T (c.run (update F (.inr i) B.map)) := by
    apply congrArg (choiLinear T)
    apply Circuit.run_congr
    rintro (x | x) _
    · simp [F]
    · by_cases h : x = i <;> simp [F,h]
  have hb := Paper.Exact.run_affine c (Finset.Subset.refl _) (.inr i)
    (Finset.mem_univ _) F (Channel.idChannel T).map D.map (↑(1/(N:ℝ)))
  rw [eq,eq,eq]
  change choiLinear T (c.run (update F (.inr i)
    (Paper.Exact.blend (Channel.idChannel T).map D.map (↑(1/(N:ℝ)))))) = _
  rw [hb,Paper.Exact.blend,map_add,map_smul,map_sub]
  rw [← Complex.coe_smul,← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem selected_choi (D : Channel T T) : MatrixMap.choi (selected c A.map D.map) =
    ∑ i : Fin N, chooser c A (Events.family (Channel.idChannel T) D
      (mixture (T := T) hN D) ∅ {i}) := by
  change choiLinear T (∑ i : Fin N, c.run (onlyB (T := T) i A.map D.map)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (choiLinear T)
  apply Circuit.run_congr
  rintro (s|s) _
  · rfl
  · by_cases h : s = i <;> simp [h, Events.family, onlyB]

theorem dominant_choi (D : Channel T T) :
    MatrixMap.choi (selected c A.map D.map) ≤
      (4*(N:ℝ)) • MatrixMap.choi (c.output A (mixture (T := T) hN D)).map := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have ht : 1/(N:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, by
    rw [div_le_iff₀ (by positivity),one_mul]; exact hn⟩
  have hs := Events.one_hit (chooser_blend c A hN D) ht (chooser_pos c A) Finset.univ
  have hx : Events.family (N := N) (Channel.idChannel T) D (mixture (T := T) hN D)
      Finset.univ ∅ = fun _ => mixture (T := T) hN D := by funext i; simp [Events.family]
  rw [hx,Finset.card_univ,Fintype.card_fin,← selected_choi] at hs
  have hp : 0 ≤ MatrixMap.choi (selected c A.map D.map) := by
    rw [selected_choi c A hN]
    exact Finset.sum_nonneg fun _ _ => chooser_pos _ _ _
  have hf := smul_le_smul_of_nonneg_right (single_chance hN) hp
  rw [one_smul,mul_smul] at hf
  have hq (B : Channel T T) :
      chooser c A (fun _ => B) = MatrixMap.choi (c.output A B).map := by
    apply congrArg (choiLinear T)
    apply Circuit.run_congr
    rintro (_|_) _ <;> rfl
  rw [hq] at hs
  exact hf.trans (smul_le_smul_of_nonneg_left hs (by positivity))

theorem onlyB_add (t : Fin N) (X Y : MatrixMap T T) :
    c.run (onlyB (T := T) t A.map (X+Y)) =
      c.run (onlyB (T := T) t A.map X) + c.run (onlyB (T := T) t A.map Y) := by
  let F : Slots M N → MatrixMap T T := onlyB (T := T) t A.map 0
  have eq (V : MatrixMap T T) : update F (.inr t) V = onlyB (T := T) t A.map V := by
    funext s
    rcases s with s|s
    · simp [F,onlyB]
    · by_cases h : s = t <;> simp [F,onlyB,h]
  simpa only [one_smul,eq] using c.run_update_add_smul (.inr t) (Finset.mem_univ _)
    F X Y 1

theorem selected_cp (B : MatrixMap T T) (hB : MatrixMap.IsCompletelyPositive B) :
    MatrixMap.IsCompletelyPositive (selected c A.map B) := by
  apply Circuit.cp_sum
  intro i
  apply Circuit.run_cp
  rintro (s|s)
  · exact A.completelyPositive
  · simp only [onlyB,Sum.elim_inr]
    split
    · exact hB
    · exact (Channel.idChannel T).completelyPositive

theorem positive_selection (hN : 0 < N) : PositiveSelection c A hN := by
  intro D B _ hb
  have hs : selected c A.map D.map - selected c A.map B =
      selected c A.map (D.map-B) := by
    rw [sub_eq_iff_eq_add]
    simp only [selected,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← onlyB_add c A i (D.map-B) B, sub_add_cancel]
  have he := selected_cp c A _ hb
  rw [← hs] at he
  have hx : MatrixMap.choi (selected c A.map B) ≤ MatrixMap.choi (selected c A.map D.map) := by
    apply sub_nonneg.mp
    change 0 ≤ choiLinear T _ - choiLinear T _
    rw [← map_sub]
    exact he.nonneg
  have h := sub_nonneg.mpr (hx.trans (dominant_choi c A hN D))
  rw [← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] at h
  change 0 ≤ (4*(N:ℂ)) • choiLinear T _ - choiLinear T _ at h
  rw [← map_smul,← map_sub] at h
  exact h.posSemidef

end QuantumSwitch.Accuracy.Allocation.Physical
