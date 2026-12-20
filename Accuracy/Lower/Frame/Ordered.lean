import Accuracy.Lower.Frame.Open
import Accuracy.Lower.Frame.Stopping

/-!
# Summing the two ordered insertion estimates

A prefix supplied to each later test is extended to one common vector.
The earlier-channel changes are orthogonal, and so are the changes at
the final channel. The sets of the two labels only need to be disjoint.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
  {X Y : Register} {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  {I J : Finset (Fin n)}

def countFactor (k : ℕ) (I : Finset (Fin n)) : ℝ := 1 + I.card / (k : ℝ)

theorem count_nonneg : 0 ≤ countFactor k I := by unfold countFactor; positivity

namespace Geometry

omit [DecidableEq R] [DecidableEq S] in
theorem test_sum [NeZero k] (G : Geometry k) (d : Bit) (x : Bool)
    {B : Matrix (S × Fin k) R ℂ} (hb : Bound (k : ℝ)⁻¹ B)
    (I : Finset (Fin n)) (v : Space C (Private k) R → ℂ) :
    ∑ s ∈ I, weight (touch C s (G.filterTest d x B) v) ≤
      4 * countFactor k I * weight v := by
  refine (G.filter_sum d x hb I v).trans (le_of_eq ?_)
  unfold countFactor
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem open_sum [NeZero k] (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound (k : ℝ)⁻¹ (side B))
    (I : Finset (Fin n)) (v : Space C (Private k) R → ℂ) :
    ∑ s ∈ I, weight (touch C s (G.opening c d mask B) v) ≤
      16 * k * countFactor k I * weight v := by
  refine (Finset.sum_le_sum (s := I) fun s _ => G.opening_touch c d mask B s v).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (G.test_sum d false hb I v)
    (by positivity : (0 : ℝ) ≤ 4 * k)).trans (le_of_eq (by ring))

variable {v : Fin n → Space C (Private k) (Block k R) → ℂ}

theorem prefix_sum [NeZero k] (G : Geometry k) (d : Bit) (x : Bool)
    {B : Matrix (S × Fin k) (Block k R) ℂ} (hb : Bound (k : ℝ)⁻¹ B)
    (hI : ∀ s ∈ I, v s ∈ sector C (Block k R) (b.last s)) (hIJ : Disjoint I J) :
    ∑ t ∈ J, weight (touch C t (G.filterTest d x B) (prior I v t)) ≤
      4 * countFactor k J * weight (∑ s ∈ I, v s) := by
  refine le_trans ?_ (G.test_sum d x hb J (∑ s ∈ I, v s))
  apply Finset.sum_le_sum
  intro t ht
  exact Base.prefix_test hI (fun hm => Finset.disjoint_left.mp hIJ hm ht) _

/-- Last insertion summed on the selected set, with the matrix of
endpoint correlations acting on the reference. -/
theorem close_sum [NeZero k] (G : Geometry k) (V : Basis k) (c d : Bit) (hcd : c ≠ d)
    (hJ : ∀ t ∈ J, b.family t = G.kraus V)
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} (hb : Bound (k : ℝ)⁻¹ (side B))
    (hI : ∀ s ∈ I, v s ∈ sector C (Block k R) (b.last s)) (hIJ : Disjoint I J) :
    weight (∑ t ∈ J, touch C t (G.closing c d B) (prior I v t)) ≤
      32 * ((k : ℝ)⁻¹)^3 * countFactor k J * weight (∑ s ∈ I, v s) := by
  have hl (t : Fin n) (ht : t ∈ J) :
      touch C t (G.closing c d B) (prior I v t) ∈ sector C S (b.last t) :=
    G.directed_last V c d hcd (hJ t ht) (closeRaw B) (Base.prior_before hI t)
  rw [Base.sum_last J _ hl]
  refine (Finset.sum_le_sum (s := J) fun t ht =>
    G.closing_fresh V c d (hJ t ht) hb (Base.prior_before hI t)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h₁ := G.prefix_sum d false (byBlock_bound hb) hI hIJ
  have h₂ := G.prefix_sum d true (bell_test_bound k R) hI hIJ
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ)⁻¹)^3)).trans (le_of_eq (by ring))

theorem close_sum_general [NeZero k] (G : Geometry k) (V : Basis k) (c d : Bit)
    (hcd : c ≠ d) (hJ : ∀ t ∈ J, b.family t = G.kraus V)
    {B : Matrix (S × Fin k) (R × Fin k) ℂ} {a : ℝ} (hb : Bound a B) (ha : 0 ≤ a)
    (hI : ∀ s ∈ I, v s ∈ sector C (Block k R) (b.last s)) (hIJ : Disjoint I J) :
    weight (∑ t ∈ J, touch C t (G.closing c d B) (prior I v t)) ≤
      16 * ((k : ℝ)⁻¹ * a) * countFactor k J * weight (∑ s ∈ I, v s) := by
  have hl (t : Fin n) (ht : t ∈ J) :
      touch C t (G.closing c d B) (prior I v t) ∈ sector C S (b.last t) :=
    G.directed_last V c d hcd (hJ t ht) (closeRaw B) (Base.prior_before hI t)
  rw [Base.sum_last J _ hl]
  refine (Finset.sum_le_sum (s := J) fun t ht =>
    G.closing_general V c d (hJ t ht) hb (Base.prior_before hI t)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (G.prefix_sum d true (bell_test_bound k R) hI hIJ)
    (by positivity : (0 : ℝ) ≤ 4 * ((k : ℝ)⁻¹ * a))).trans (le_of_eq (by ring))

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
