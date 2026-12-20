import QuantumSwitch.Young.Calculus
import QuantumSwitch.Young.Shapes
import Mathlib.GroupTheory.Perm.Sign

/-!
# Isotypic projections and the transposition sum

The sector of a diagram is the sum of its path spaces. Shape multipliers
commute with all permutations because an adjacent transposition couples
at most two words, with the same multiset of contents.
-/

open Equiv Matrix
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {ρ : Perm (Fin n) →* Matrix E E ℂ} {x : Fin n → ℝ} {v : E → ℂ}
  {i j : Fin n}

def diagram (x : Fin n → ℝ) : YoungDiagram := shapeOf (word x)

theorem Weight.diagram_eq (hx : Weight ρ x) (h : UnitaryRep ρ) :
    diagram x = (hx.admissible h).shape := shapeOf_eq _

theorem Weight.size (hx : Weight ρ x) (h : UnitaryRep ρ) :
    (diagram x).card = n := by
  rw [hx.diagram_eq h]
  exact (hx.admissible h).shape_size

theorem Weight.permuted (hx : Weight ρ x) (h : UnitaryRep ρ) {g : Perm (Fin n)}
    (hg : Weight ρ (x ∘ g)) : diagram (x ∘ g) = diagram x := by
  rw [hx.diagram_eq h, hg.diagram_eq h]
  exact (hx.admissible h).shape_perm (σ := g) (hg.admissible h)

theorem Joint.omega (e : Joint ρ x v) (hv : v ≠ 0) (h : UnitaryRep ρ) :
    Ω ρ *ᵥ v = (total (diagram x) : ℂ) • v := by
  have hx : Weight ρ x := ⟨v,hv,e⟩
  rw [Ω, sum_mulVec, hx.diagram_eq h, ← (hx.admissible h).sum,
    Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e i, ← hx.cast_word h i]
  ext a
  simp [Complex.real_smul]

theorem spectral_adjacent (h : UnitaryRep ρ) (f : YoungDiagram → ℂ)
    (hij : i.val + 1 = j.val) : Commute (spectral h (f ∘ shapeOf)) (S ρ i j) := by
  apply ext_joint h
  intro x v hv e
  have hx : Weight ρ x := ⟨v,hv,e⟩
  let δ := x j - x i
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (hx.adj_ne h hij).symm
  let w := δ • (S ρ i j *ᵥ v) - v
  have hw : spectral h (f ∘ shapeOf) *ᵥ w = f (diagram x) • w := by
    by_cases hz : w = 0
    · rw [hz, mulVec_zero, smul_zero]
    have hw' : Weight ρ (x ∘ swap i j) := ⟨w,hz,e.interchange hij⟩
    exact (spectral_apply h (f ∘ shapeOf) (e.interchange hij)).trans
      (congrArg (fun μ => f μ • w) (hx.permuted h hw'))
  unfold w at hw
  rw [mulVec_sub, mulVec_smul, spectral_apply h _ e, smul_sub, smul_comm (f _) δ] at hw
  have he : δ • (spectral h (f ∘ shapeOf) *ᵥ (S ρ i j *ᵥ v)) =
      δ • (f (diagram x) • (S ρ i j *ᵥ v)) := sub_left_inj.mp hw
  rw [← mulVec_mulVec, ← mulVec_mulVec, spectral_apply h _ e, mulVec_smul]
  exact smul_right_injective (E → ℂ) hδ he

theorem commute_all_of_adjacent {R : Type*} [Ring R] (r : Perm (Fin n) →* R) (A : R)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → Commute A (S r i j))
    (g : Perm (Fin n)) : Commute A (r g) := by
  have hs (i j : Fin n) (hi : i < j) : Commute A (S r i j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases he : i.val + 1 = j.val
      · exact h i j he
      let k : Fin n := ⟨j.val - 1,by omega⟩
      have hk : k.val + 1 = j.val := by dsimp [k]; omega
      have ht := h k j hk
      have hb := (ht.mul_right (ih k (by omega) (by omega))).mul_right ht
      unfold S at *
      rw [← map_mul, ← map_mul, swap_mul_swap_mul_swap (by omega : i ≠ k) hi.ne,
        swap_comm j i] at hb
      exact hb
  induction g using Perm.swap_induction_on with
  | one => rw [map_one]; exact Commute.one_right A
  | swap_mul g i j hij ih =>
    rw [map_mul]
    refine Commute.mul_right ?_ ih
    rcases hij.lt_or_gt with hl|hl
    · exact hs i j hl
    · rw [swap_comm]; exact hs j i hl

theorem spectral_perm (h : UnitaryRep ρ) (f : YoungDiagram → ℂ) (g : Perm (Fin n)) :
    Commute (spectral h (f ∘ shapeOf)) (ρ g) :=
  commute_all_of_adjacent ρ _ (fun _ _ e => spectral_adjacent h f e) g

def sector (h : UnitaryRep ρ) (μ : YoungDiagram) : Matrix E E ℂ :=
  cut h fun z => shapeOf z = μ

theorem sector_apply (h : UnitaryRep ρ) (μ : YoungDiagram) (e : Joint ρ x v) :
    sector h μ *ᵥ v = if diagram x = μ then v else 0 := cut_apply h _ e

theorem sector_perm (h : UnitaryRep ρ) (μ : YoungDiagram) (g : Perm (Fin n)) :
    Commute (sector h μ) (ρ g) := spectral_perm h (fun ν => if ν = μ then 1 else 0) g

theorem sector_adjoint (h : UnitaryRep ρ) (μ : YoungDiagram) :
    (sector h μ)ᴴ = sector h μ := cut_adjoint _ _

theorem sector_square (h : UnitaryRep ρ) (μ : YoungDiagram) :
    sector h μ * sector h μ = sector h μ := cut_square _ _

theorem sector_orthogonal (h : UnitaryRep ρ) {μ ν : YoungDiagram} (hne : μ ≠ ν) :
    sector h μ * sector h ν = 0 := by
  apply ext_joint h
  intro x v _ e
  rw [← mulVec_mulVec, sector_apply h ν e, zero_mulVec]
  split
  · rename_i he
    rw [sector_apply h μ e, he, ite_eq_right hne.symm]
  exact mulVec_zero _

theorem sector_sum (h : UnitaryRep ρ) : ∑ μ ∈ shapes n, sector h μ = 1 := by
  apply ext_joint h
  intro x v hv e
  have hx : Weight ρ x := ⟨v,hv,e⟩
  rw [sum_mulVec, one_mulVec]
  simp_rw [fun μ => sector_apply h μ e]
  simp [hx.size h]

theorem omega_sector (h : UnitaryRep ρ) (μ : YoungDiagram) :
    Ω ρ * sector h μ = (total μ : ℂ) • sector h μ := by
  apply ext_joint h
  intro x v hv e
  rw [← mulVec_mulVec, smul_mulVec, sector_apply h μ e]
  split
  · rename_i he
    rw [e.omega hv h, he]
  rw [mulVec_zero, smul_zero]

end QuantumSwitch.Young
