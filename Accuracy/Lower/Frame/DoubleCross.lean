import Accuracy.Lower.Frame.DoublePair
import Accuracy.Lower.Frame.Store

/-!
# Overlap of the equal-slot terms at distinct times

The earlier term stores x privately, leaving a seed that is independent
of x. The later term contracts with the base isometry, selecting the
incoming indices y on one side and x on the other. Summing squared
weights over these two sets of indices cancels the potential factor k.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped Kronecker

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R : Type} [DecidableEq R] [Fintype R]
  {B : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}

omit [DecidableEq R] in
theorem overlap_expose (u v : Space C (Private k) (Block k R) → ℂ) :
    overlap u v = ∑ p, overlap (expose C (Private k) R p u) (expose C (Private k) R p v) := by
  simp only [overlap, expose, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]

theorem contract_overlap {U : Type} [Fintype U] {a : ℂ} (ha : ‖a‖ ≤ 1) (u v : U → ℂ) :
    (a * overlap u v).re ≤ (weight u + weight v)/2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  refine ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (overlap_bound u v)).trans ?_
  nlinarith only [Real.sq_sqrt (weight_nonneg u), Real.sq_sqrt (weight_nonneg v),
    sq_nonneg (Real.sqrt (weight u) - Real.sqrt (weight v))]

theorem recordOp_comm {s t : Fin n} (hst : s ≠ t) (M N : CMatrix (Private k))
    (v : Space C (Private k) R → ℂ) :
    recordOp C R s M (recordOp C R t N v) = recordOp C R t N (recordOp C R s M v) :=
  recordOp_touch hst M _ v

namespace Motion

variable [NeZero k] (m : Motion b B c d P v) {s u : Fin n}

theorem same_pair (hB : B.Fits b) (hz : B.G.face c d * P = 0)
    (hs : s ∈ B.slots) (hu : u ∈ B.slots) (hsu : s < u)
    (mask : Finset (Pair k)) {p : Pair k} (hm : p ∈ mask) :
    overlap (expose C (Private k) R p (m.same mask u))
      (expose C (Private k) R p (m.same mask s)) =
      meanDiag P * overlap
        (incoming C R b u d p.2 (recordOp C R s (B.G.writeX c p.1)ᴴ v))
        (incoming C R b u c p.1 (grab C (Private k) R p.2 (m.seed s))) := by
  rw [m.same_entry mask hm u, m.same_store mask hm s, recordOp_adjoint, map_smul, map_sum]
  simp_rw [recordOp_comm (ne_of_lt hsu)]
  exact B.G.combined_pair B.V c d P p (hB u hu) (fun l =>
    replacement_touch (m.step u hu l) hsu ((1 : CMatrix R) ⊗ₖ (B.G.writeX c p.1)ᴴ))
    (m.seed_history hB hz hs hsu p.2)

set_option maxHeartbeats 600000 in
theorem same_cross (hB : B.Fits b) (hp : Bound 1 P) (hz : B.G.face c d * P = 0)
    (hs : s ∈ B.slots) (hu : u ∈ B.slots) (hsu : s < u) (mask : Finset (Pair k)) :
    (overlap (m.same mask u) (m.same mask s)).re ≤ 4 * weight v := by
  let a x := recordOp C R s (B.G.writeX c x)ᴴ v
  let z y := grab C (Private k) R y (m.seed s)
  let f (p : Pair k) := weight (incoming C R b u d p.2 (a p.1))
  let g (p : Pair k) := weight (incoming C R b u c p.1 (z p.2))
  have hv := replacement_before (m.step u hu (0,0))
  have hf : ∑ p, f p ≤ 4 * weight v := by
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (B.G.writeX_sum c s v)
    exact Finset.sum_le_sum fun x _ => incoming_sum (recordOp_before hsu (B.G.writeX c x)ᴴ hv) d
  have hg : ∑ p, g p ≤ 4 * weight v := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans ?_ (m.seed_weight hp hs)
    rw [← weight_grab]
    exact Finset.sum_le_sum fun y _ => incoming_sum (m.seed_history hB hz hs hsu y) c
  rw [overlap_expose, Complex.re_sum]
  calc
    _ ≤ ∑ p, (f p + g p)/2 := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hm : p ∈ mask
      · rw [m.same_pair hB hz hs hu hsu mask hm]
        exact contract_overlap (meanDiag_bound hp) _ _
      · rw [m.same_zero mask hm, overlap_zero_left, Complex.zero_re]
        exact div_nonneg (add_nonneg (weight_nonneg _) (weight_nonneg _)) (by norm_num)
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hf,hg]

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
