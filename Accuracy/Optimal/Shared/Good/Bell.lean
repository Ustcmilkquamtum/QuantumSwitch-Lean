import Accuracy.Optimal.Shared.Good.Lift
import Accuracy.Optimal.Precision.GoodTail

/-! # Bounding any subset of the occupied Bell terms -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Young (rowCut rowCut_adjoint)
open Young.Bell Precision

def bellList (u : Mask q) : CMatrix (Tape k q × Fin k) :=
  ∑ s ∈ u, ∑ y, ∑ z, atSite s
    (factor (Matrix.single y z (1:ℂ)) (1 : CMatrix (Data k))) ⊗ₖ columnUnit (y,z)

theorem bell_entry (u : Mask q) (x y : Tape k q) (i j : Fin k) :
    bellList u (x,i) (y,j) =
      ∑ s ∈ u, atSite s (factor (Matrix.single i j (1:ℂ)) (1 : CMatrix (Data k))) x y := by
  simp [bellList,Matrix.sum_apply,columnUnit,unitEntry,mul_ite,ite_and,
    Finset.sum_ite_irrel]

def partialBell (s u : Mask q) : CMatrix (Lift k s) :=
  join3 (∑ i ∈ localSet s u, Score.port (1 : CMatrix (Fin k)) i)
    (1 : CMatrix (Words s.card (Data k)))

theorem bell_lift (u : Mask q) : bellList (k:=k) u = lift fun s => partialBell s u := by
  refine lift_ext _ (fun s p z i j => ?_) (fun s t h p z i j => ?_)
  · rw [bell_entry,partialBell,join3_entry,Matrix.sum_apply,Finset.sum_mul,localSet,
      Finset.sum_filter]
    conv_lhs =>
      rw [← Finset.univ_inter u,← Finset.filter_mem_eq_inter,Finset.sum_filter]
    have he (a : Fin q) (ha : a ∉ s) :
        atSite a (factor (Matrix.single i j (1:ℂ)) 1) (inject s p) (inject s z) = 0 := by
      rw [atSite_entry,inject_none p ha,inject_none z ha]
      exact zero_mul _
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => by simp [he a ha]),
      ← sum_inside]
    apply Finset.sum_congr rfl
    intro a _
    simp only [factor_entry,oneSite,Matrix.kroneckerMap_apply,site_one,port_entry]
  · obtain ⟨r,hr⟩ := mask_witness h p z
    rw [bell_entry]
    apply Finset.sum_eq_zero
    intro a _
    rw [atSite_entry]
    by_cases ha : r = a
    · subst a
      rw [factor_inactive _ _ _ _ hr,zero_mul]
    rw [ite_eq_right (fun e => hr (congrArg Option.isSome (e r ha))),mul_zero]

theorem partial_le [NeZero k] (s u : Mask q) {h : ℕ} (hh : 0 < h) :
    let P := (1 : CMatrix (Fin k)) ⊗ₖ cap (Fin k) (Data k) s.card h
    P * partialBell s u * P ≤ (k + (h:ℝ)) • (1 : CMatrix (Lift k s)) := by
  have he : (∑ i ∈ localSet s u, Score.port (1 : CMatrix (Fin k)) i) ≤
      aligned (Fin k) s.card := by
    rw [← port_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      port_nonneg i
  let P := (1 : CMatrix (Fin k)) ⊗ₖ rowCut (Fin k) s.card h
  have hp : Pᴴ = P := by simp [P,conjTranspose_kronecker,rowCut_adjoint]
  have hm := (Matrix.le_iff.mp he).conjTranspose_mul_mul_same P
  rw [hp,Matrix.mul_sub,Matrix.sub_mul] at hm
  have ha := (Matrix.le_iff.mpr hm).trans (aligned_le (Fin k) s.card h hh)
  dsimp only
  rw [join3_cap,partialBell,join3_mul,join3_mul,Matrix.one_mul,Matrix.one_mul]
  simpa only [join3_smul,join3_one,Fintype.card_fin] using
    join3_mono ha (Matrix.PosSemidef.one (n := Words s.card (Data k))).nonneg

theorem bell_le [NeZero k] (u : Mask q) {h : ℕ} (hh : 0 < h) :
    let P := trim k q h ⊗ₖ (1 : CMatrix (Fin k))
    P * bellList u * P ≤ (k + (h:ℝ)) • (1 : CMatrix (Tape k q × Fin k)) := by
  dsimp only
  rw [lift_trim,bell_lift,lift_mul,lift_mul,← lift_const]
  exact lift_mono fun s => partial_le s u hh

end QuantumSwitch.Accuracy.Optimal.Shared.Good
