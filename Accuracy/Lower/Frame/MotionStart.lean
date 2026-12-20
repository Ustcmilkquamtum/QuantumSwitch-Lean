import Accuracy.Lower.Frame.Motion

/-!
# Differentiating before the earlier transfer

The local test at s is itself allowed to read its record. Extending the
prefix past s thus requires first deleting the term a_s. The diagonal
cost is controlled by the single-site bound for the normalized row of
matrix units.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R : Type} [DecidableEq R] [Fintype R]
  {B A : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}
  {u : Fin n}

namespace Geometry

theorem collect_one [NeZero k] (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    (s : Fin n) (w : Space C (Private k) (Block k R) → ℂ) :
    weight (touch C s (G.opening c d mask (collect k R)) w) ≤ 16 * weight w := by
  have h := touch_bound (G.opening_bound c d mask (collect_bound k R) (by positivity)) s w
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  exact h.trans (le_of_eq (by field_simp))

theorem collect_sum [NeZero k] (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    (I : Finset (Fin n)) (w : Space C (Private k) (Block k R) → ℂ) :
    ∑ s ∈ I, weight (touch C s (G.opening c d mask (collect k R)) w) ≤
      16 * countFactor k I * weight w := by
  refine (Finset.sum_le_sum (s := I) fun s _ => G.opening_touch c d mask (collect k R) s w).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (G.filter_sum d false (collect_side k R) I w)
    (by positivity : (0 : ℝ) ≤ 4 * k)).trans (le_of_eq ?_)
  unfold countFactor
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

theorem collect_prefix [NeZero k] (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    {I : Finset (Fin n)} {w : Fin n → Space C (Private k) (Block k R) → ℂ}
    (hw : ∀ s ∈ I, w s ∈ sector C (Block k R) (b.last s)) :
    ∑ s ∈ I, weight (touch C s (G.opening c d mask (collect k R)) (prior I w s)) ≤
      64 * countFactor k I * weight (∑ s ∈ I, w s) := by
  refine (Finset.sum_le_sum (s := I) fun s hs => Base.prefix_test_erase hw hs
    (G.opening c d mask (collect k R))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have he := Finset.sum_le_sum (s := I) fun s _ => G.collect_one c d mask s (w s)
  rw [← Finset.mul_sum, ← Base.sum_last _ _ hw] at he
  have h₁ := G.collect_sum c d mask I (∑ s ∈ I, w s)
  have h₂ := mul_nonneg (show 0 ≤ countFactor k I - 1 by
    unfold countFactor; rw [add_sub_cancel_left]; positivity) (weight_nonneg (∑ s ∈ I, w s))
  linarith only [he, h₁, h₂]

end Geometry

namespace Motion

variable (m : Motion b B c d P v)

/-- The derivative acts at u<s before both transfer marks. -/
def early (mask : Finset (Pair k)) (s : Fin n) : Space C (Private k) (Block k R) → ℂ :=
  touch C s (B.G.opening c d mask (collect k R))
    (prior B.slots (fun u => gather (m.resp u)) s)

/-- Both the derivative and the earlier mark act at s. -/
def same (mask : Finset (Pair k)) (s : Fin n) : Space C (Private k) (Block k R) → ℂ :=
  touch C s (B.G.opening c d mask (collect k R)) (gather (m.resp s))

theorem early_last (hB : B.Fits b) (hcd : c ≠ d) (hz : B.G.face c d * P = 0)
    (mask : Finset (Pair k)) (s : Fin n) (hs : s ∈ B.slots) :
    m.early mask s ∈ sector C (Block k R) (b.last s) :=
  B.G.directed_last B.V c d hcd (hB s hs) (openRaw mask (collect k R))
    (Base.prior_before (m.gather_last hB hz) s)

theorem early_bound [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hcd : c ≠ d)
    (hp : Bound 1 P) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k)) :
    weight (∑ s ∈ B.slots, m.early mask s) ≤ 128 * (n : ℝ)^2 * weight v := by
  rw [Base.sum_last _ _ (m.early_last hB hcd hz mask)]
  refine (B.G.collect_prefix c d mask (m.gather_last hB hz)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (B.count_le hkn) (by positivity))
    (m.gather_sum hB hp hz) (weight_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

theorem same_bound [NeZero k] (hp : Bound 1 P) (mask : Finset (Pair k))
    (s : Fin n) (hs : s ∈ B.slots) :
    weight (m.same mask s) ≤ 16 * k * weight v :=
  (B.G.collect_one c d mask s (gather (m.resp s))).trans
    ((mul_le_mul_of_nonneg_left (m.gather_bound hp hs) (by norm_num : (0 : ℝ) ≤ 16)).trans
      (le_of_eq (mul_assoc _ _ _).symm))

theorem same_before (hB : B.Fits b) (hz : B.G.face c d * P = 0) (mask : Finset (Pair k))
    {s t : Fin n} (hs : s ∈ B.slots) (hst : s < t) :
    m.same mask s ∈ sector C (Block k R) (b.before t.val) :=
  Base.touch_before hst _ (Base.earlier (m.gather_last hB hz s hs) hst)

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
