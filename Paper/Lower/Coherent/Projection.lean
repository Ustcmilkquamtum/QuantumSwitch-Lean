import Paper.Lower.Coherent.Spread
import Paper.Lower.Coherent.Trim

/-!
# Preservation of the output inner product and comparison of losses
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

namespace Lists

variable {N m n : ℕ} {E K R : Type} [Fintype E] [DecidableEq E] [Fintype K]
  [Fintype R] [DecidableEq R] (L : Lists N (m+1) (n+1)) (ι : R ↪ E) (d : E)

def source (h : PairFamily N E K) : L.Outside K d × Input R m n → ℂ :=
  encode (L.captured ι d h)

def total (h : PairFamily N E K) :=
  ∑ p, ∑ t, weight (h (L.left p) (L.right t))

def same (h g : PairFamily N E K) :=
  ∑ p, ∑ t, overlap (h (L.left p) (L.right t)) (g (L.left p) (L.right t))

def discarded (h : PairFamily N E K) (k : ℕ) :=
  ∑ p, ∑ t, weight (h (L.left p) (L.right t) - L.trim ι h p t k)

omit [DecidableEq R] in
theorem source_mass {h : PairFamily N E K} (hu : L.Supported ι d h) :
    weight (L.source ι d h) = L.total h := by
  rw [source,encode_weight]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ =>
    L.capture_mass ι d hu p t

omit [DecidableEq R] in
theorem source_overlap {h : PairFamily N E K} (hu : L.Supported ι d h)
    (g : PairFamily N E K) :
    overlap (L.source ι d h) (L.source ι d g) = L.same h g := by
  rw [source,source,encode_overlap]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ =>
    L.capture_overlap ι d hu g p t

theorem source_loss (h : PairFamily N E K) (k : ℕ) :
    weight (L.source ι d h - bundle (P R m n k) (L.source ι d h)) ≤ L.discarded ι h k := by
  rw [source,cut_entries,encode_sub,encode_weight]
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ => L.loss_le ι d h p t k

theorem output_mass {h : PairFamily N E K} (hu : L.Supported ι d h) :
    weight (bundle (insertions R m n) (L.source ι d h)) = weight (L.collect ι d h) := by
  refine Fintype.sum_of_injective _ (L.output_injective ι d) _ _ ?_ ?_
  · intro z hz
    simp [L.collect_zero ι d hu z hz]
  · intro z
    rw [L.collect_output]
    rfl

theorem output_overlap {h : PairFamily N E K} (hu : L.Supported ι d h)
    (g : PairFamily N E K) :
    overlap (bundle (insertions R m n) (L.source ι d h))
      (bundle (insertions R m n) (L.source ι d g)) =
      overlap (L.collect ι d h) (L.collect ι d g) := by
  refine Fintype.sum_of_injective _ (L.output_injective ι d) _ _ ?_ ?_
  · intro z hz
    simp [L.collect_zero ι d hu z hz]
  · intro z
    rw [L.collect_output,L.collect_output]
    rfl

variable [Nonempty R] {q k : ℕ}

theorem mass_bound (hk : (k : ℝ) / Fintype.card R ≤ 1/2)
    {h : PairFamily N E K} (hu : L.Supported ι d h) :
    L.total h ≤ 4 * weight (L.collect ι d h) + L.discarded ι h k := by
  have h' := mass hk (L.source ι d h)
  rw [L.source_mass ι d hu,L.output_mass ι d hu] at h'
  exact h'.trans (add_le_add le_rfl (L.source_loss ι d h k))

theorem different_bound (hm : m ≤ q) (hn : n ≤ q) (k : ℕ)
    {h g : PairFamily N E K} (hu : L.Supported ι d h) (hv : L.Supported ι d g) :
    ‖overlap (L.collect ι d h) (L.collect ι d g) - L.same h g‖ ≤
      (2 * ((k : ℝ) / Fintype.card R) + ((k : ℝ) / Fintype.card R)^2) *
        ((L.total h + L.total g) / 2) +
      ((1 + (q : ℝ) / Fintype.card R)^2 + 1) *
        ((L.discarded ι h k + L.discarded ι g k) / 2) := by
  have h' := Coherent.compare hm hn k (L.source ι d h) (L.source ι d g)
  rw [L.output_overlap ι d hu,L.source_overlap ι d hu,L.source_mass ι d hu,
    L.source_mass ι d hv] at h'
  exact h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (L.source_loss ι d h k)
      (L.source_loss ι d g k)) (by norm_num)) (by positivity)))

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
