import QuantumSwitch.Young.Orbit
import QuantumSwitch.Young.Symmetry
import Mathlib.LinearAlgebra.Trace

/-!
# Trace of the excluded first-row sectors

The relevant symmetric subspaces need not be disjoint. Spanning by their
orbit indicators gives an upper bound, with no assumption of independence
between overlapping subsets.
-/

open Equiv Matrix QIT Module
open scoped Classical
noncomputable section
namespace QuantumSwitch.Young

variable {n k : ℕ} {T : Type} [Fintype T] [DecidableEq T]

section Rank

variable {E : Type} [Fintype E] [DecidableEq E]

theorem trace_projection {A : Matrix E E ℂ} (ha : A * A = A) :
    A.trace = (finrank ℂ (LinearMap.range A.toLin') : ℂ) := by
  have hi : IsIdempotentElem A.toLin' := by
    change A.toLin'.comp A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, ha]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace]

theorem range_joint {ρ : Perm (Fin n) →* Matrix E E ℂ} (h : UnitaryRep ρ)
    (A : Matrix E E ℂ) (U : Submodule ℂ (E → ℂ))
    (ha : ∀ x v, v ≠ 0 → Joint ρ x v → A *ᵥ v ∈ U) :
    LinearMap.range A.toLin' ≤ U := by
  rintro _ ⟨v,rfl⟩
  rw [Matrix.toLin'_apply, ← Matrix.mul_one A, ← resolve h, Matrix.mul_sum, sum_mulVec]
  apply Submodule.sum_mem
  intro i _
  rw [← mulVec_mulVec, vecMulVec_mulVec]
  have he : ∀ c : ℂ, MulOpposite.op c • (vec h i) = c • (vec h i) := by
    intro c
    ext j
    exact mul_comm _ _
  rw [he, mulVec_smul]
  exact U.smul_mem _ (ha _ _ (vec_ne h i) (vec_joint h i))

end Rank

namespace Orbit

def indicator (t : Σ s : Subsets n k, Code T s) (w : Words n T) : ℂ :=
  if code t.1 w = t.2 then 1 else 0

theorem symmetric_span (s : Subsets n k) (v : Words n T → ℂ)
    (h : SymmetricOn (wires T n) 1 s.val v) :
    v ∈ Submodule.span ℂ (Set.range (indicator (T := T) (n := n) (k := k))) := by
  have hv : ∀ i ∈ s.val, ∀ j ∈ s.val, ∀ w : Words n T, v (w ∘ swap i j) = v w := by
    intro i hi j hj w
    by_cases he : i = j
    · simp [he]
    have ha := congrFun (h i hi j hj he) w
    rw [S, one_smul, wires_mul] at ha
    exact ha
  let c : Code T s → ℂ := fun b =>
    if he : ∃ w : Words n T, code s w = b then v (Classical.choose he) else 0
  have hc (x : Words n T) : c (code s x) = v x := by
    have he : ∃ w : Words n T, code s w = code s x := ⟨x,rfl⟩
    unfold c
    rw [dite_eq_left he]
    exact same_code s v hv (Classical.choose_spec he)
  have he : v = ∑ b : Code T s, c b • indicator ⟨s,b⟩ := by
    ext x
    simp [Finset.sum_apply, indicator, mul_ite, hc]
  rw [he]
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s,b⟩,rfl⟩)

theorem span_dimension (T : Type) [Fintype T] [DecidableEq T] (n k : ℕ) :
    finrank ℂ (symmetrySpan (wires T n) 1 k) ≤
      n.choose k * (Fintype.card T + k - 1).choose k * (Fintype.card T) ^ (n-k) := by
  rw [← count_codes]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_range_le_card
    (R := ℂ) (indicator (T := T) (n := n) (k := k)))
  apply Submodule.span_le.mpr
  rintro v ⟨s,hs,hv⟩
  exact symmetric_span ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩ v hv

end Orbit

theorem outside_rows (T : Type) [Fintype T] [DecidableEq T] (n k : ℕ) :
    LinearMap.range (1 - rowCut T n k : CMatrix (Words n T)).toLin' ≤
      symmetrySpan (wires T n) 1 (k+1) := by
  apply range_joint (wires_unitary T n)
  intro x v hv e
  rw [sub_mulVec, one_mulVec, rowCut, cut_apply _ _ e]
  split
  · rw [sub_self]; exact Submodule.zero_mem _
  rename_i hh
  rw [sub_zero]
  exact long_row (wires_unitary T n) e hv (Nat.lt_of_not_ge hh)

theorem outside_cols (T : Type) [Fintype T] [DecidableEq T] (n k : ℕ) :
    LinearMap.range (1 - colCut T n k : CMatrix (Words n T)).toLin' ≤
      symmetrySpan (wires T n) (-1) (k+1) := by
  apply range_joint (wires_unitary T n)
  intro x v hv e
  rw [sub_mulVec, one_mulVec, colCut, cut_apply _ _ e]
  split
  · rw [sub_self]; exact Submodule.zero_mem _
  rename_i hh
  rw [sub_zero]
  exact long_col (wires_unitary T n) e hv (Nat.lt_of_not_ge hh)

/-- Equation (100) before the binomial-coefficient estimates. Also valid for k ≥ n. -/
theorem row_trace (T : Type) [Fintype T] [DecidableEq T] (n k : ℕ) :
    let d := Fintype.card T
    let ℓ := k + 1
    ‖(1 - rowCut T n k).trace‖ ≤
      (n.choose ℓ : ℝ) * ((d + ℓ - 1).choose ℓ : ℝ) * (d : ℝ) ^ (n - ℓ) := by
  intro d ℓ
  have hi : (1 - rowCut T n k) * (1 - rowCut T n k) = 1 - rowCut T n k := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, rowCut_square,
      sub_self, sub_zero]
  rw [trace_projection hi, Complex.norm_natCast]
  exact_mod_cast (Submodule.finrank_mono (outside_rows T n k)).trans
    (Orbit.span_dimension T n (k+1))

end QuantumSwitch.Young
