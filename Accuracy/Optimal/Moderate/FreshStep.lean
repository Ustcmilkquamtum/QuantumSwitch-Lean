import Accuracy.Optimal.Moderate.Average

/-!
# One physical step with arbitrary postprocessing on the captured input

A chosen submission may split into any finite family of memory updates.
The bound includes the probability of the chosen physical stage.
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

variable {R : Type} [Fintype R] {W : R → Type} [∀ r, Fintype (W r)]
    [Fintype A] [DecidableEq A] {I : Finset (Fin n)} {u : Batch C A}

omit [NeZero k] [DecidableEq A] in
theorem stageX_total {G : Type} [Fintype G] (t : Fin n)
    (M : ∀ r, Matrix (Fin k × W r) (Fin k × A) ℂ)
    (hM : Bound 1 (∑ r, (M r)ᴴ * M r)) (v : Table n k (A × G)) :
    ∑ r, weight (stageX t (M r) v) ≤ weight v := by
  let P := ∑ r, (M r)ᴴ * M r
  have h : ((∑ r, weight (stageX t (M r) v) : ℝ) : ℂ) = overlap v (stageX t P v) := by
    unfold P
    rw [Complex.ofReal_sum,stageX_sum,overlap_sum_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← overlap_self,← stageX_comp,stageX_adjoint t (M r)ᴴ,Matrix.conjTranspose_conjTranspose]
  have hh := congrArg Complex.re h
  rw [Complex.ofReal_re] at hh
  rw [hh]
  have he : weight (stageX t P v) ≤ 1 * weight v := stageX_bound t hM v
  linarith only [he,overlap_re_le v (stageX t P v)]

theorem fresh_step (hp : 0 ≤ p) (hb : b.family s = query D.L p V)
    (hu : Before b s u) (d : Bit) (whole : Bool) (hs : s ∉ I)
    [∀ r, DecidableEq (W r)] (M : ∀ r, Matrix (Fin k × W r) (Fin k × A) ℂ)
    (hM : Bound 1 (∑ r, (M r)ᴴ * M r)) :
    ∑ r, weight (averaging whole (insert s I) (stageX s (M r) (release C s D d u))) ≤
      symRate k I.card * (rate p d * weight (averaging whole I u)) := by
  let v := averaging whole I u
  let w := release C s D d v
  have hw : TraceLaw s w := (hu.avg whole I).trace hp hb d
  have he : weight w ≤ rate p d * weight v := (hu.avg whole I).release_weight hp hb d
  have ht : ∑ r, weight (stageX s (M r) w) ≤ rate p d * weight v :=
    (stageX_total s M hM w).trans he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (symRate_nonneg _ _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hav : stageX s (M r) w = averaging whole I (stageX s (M r) (release C s D d u)) := by
    rw [stageX_avg whole hs,release_avg whole hs]
  have hm : Young.SymmetricOn (shufRep n k (W r × Space C (Private k) (Fin k)) whole) 1 I (stageX s (M r) w) := by
    rw [hav]
    exact subsetSym_symmetric _ _ _
  have hx := (hw.applyX (M r)).global.append hs hm
  rw [hav,avg_absorb whole (Finset.subset_insert _ _)] at hx
  rw [hav]
  exact hx


end QuantumSwitch.Accuracy.Optimal.Moderate
