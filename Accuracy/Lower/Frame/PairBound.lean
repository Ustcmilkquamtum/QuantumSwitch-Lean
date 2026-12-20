import Accuracy.Lower.Frame.Ordered

/-!
# Ordered pairs of opposite labels

The two locations are allowed to be arbitrary disjoint subsets of
times. Hence the estimates can be applied again after any truncation
of the schedule. The auxiliary matrix can change the spectator space,
which permits a direct sum over all matrix units in one application.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {R S U : Type} [Fintype R] [Fintype S] [Fintype U]
  [DecidableEq R] [DecidableEq S] [DecidableEq U] {X Y : Register}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}

structure Location (k n : ℕ) where
  G : Geometry k
  V : Basis k
  slots : Finset (Fin n)

namespace Location

def Fits (A : Location k n) (b : Base (Wire k) (Private k) n) : Prop :=
  ∀ t ∈ A.slots, b.family t = A.G.kraus A.V

def cut (A : Location k n) (s : Fin n) : Location k n :=
  { A with slots := A.slots.filter fun j => j < s }

variable {A B : Location k n} {a : ℝ} {c d : Bit}

theorem Fits.cut (ha : A.Fits b) (s : Fin n) : (A.cut s).Fits b :=
  fun j hj => ha j (Finset.mem_filter.mp hj).1

theorem card_le (A : Location k n) : (A.slots.card : ℝ) ≤ n :=
  by exact_mod_cast (A.slots.card_le_univ.trans (le_of_eq (Fintype.card_fin _)))

theorem count_le [NeZero k] (A : Location k n) (hkn : k ≤ n) :
    countFactor k A.slots ≤ 2 * n * (k : ℝ)⁻¹ := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  unfold countFactor
  field_simp
  linarith only [A.card_le, hk']

def first (B : Location k n) (c d : Bit) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (v : Space C (Private k) R → ℂ)
    (s : Fin n) : Space C (Private k) (Block k S) → ℂ :=
  touch C s (B.G.opening c d mask D) v

def ordered (B A : Location k n) (c d : Bit) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (E : Matrix (U × Fin k) (S × Fin k) ℂ)
    (v : Space C (Private k) R → ℂ) : Space C (Private k) U → ℂ :=
  ∑ t ∈ A.slots, touch C t (A.G.closing c d E) (prior B.slots (B.first c d mask D v) t)

variable {v : Space C (Private k) R → ℂ}
  {D : Matrix (S × Fin k) (R × Fin k) ℂ} {E : Matrix (U × Fin k) (S × Fin k) ℂ}

theorem first_last (hB : B.Fits b) (hcd : c ≠ d) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (hv : v ∈ sector C R (b.before 0)) :
    ∀ s ∈ B.slots, B.first c d mask D v s ∈ sector C (Block k S) (b.last s) := by
  intro s hs
  exact B.G.directed_last B.V c d hcd (hB s hs) (openRaw mask D)
    (sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hv)

theorem first_bound (hB : B.Fits b) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hD : Bound a D) (ha : 0 ≤ a) (hv : v ∈ sector C R (b.before 0)) :
    weight (∑ s ∈ B.slots, B.first c d mask D v s) ≤ 16 * k * n * a * weight v := by
  rw [Base.sum_last _ _ (first_last hB hcd mask D hv)]
  refine (Finset.sum_le_sum (s := B.slots) fun s _ =>
    touch_bound (B.G.opening_bound c d mask hD ha) s v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right B.card_le
    (mul_nonneg (by positivity) (weight_nonneg _))).trans (le_of_eq (by ring))

/-- The sharper estimate when the endpoint correlation is inserted last. -/
theorem ordered_bound [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hD : Bound a D) (ha : 0 ≤ a) (hE : Bound (k : ℝ)⁻¹ (side E))
    (hv : v ∈ sector C R (b.before 0)) :
    weight (B.ordered A c d mask D E v) ≤
      1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^3 * a * weight v := by
  refine (A.G.close_sum A.V c d hcd hA hE (first_last hB hcd mask D hv) hBA).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (A.count_le hkn) (by positivity))
    (first_bound hB hcd mask hD ha hv) (weight_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

/-- The variant with the endpoint correlation at the earlier position. -/
theorem ordered_bound_rev [NeZero k] (hkn : k ≤ n) (hB : B.Fits b) (hA : A.Fits b)
    (hBA : Disjoint B.slots A.slots) (hcd : c ≠ d) (mask : Finset (Pair k))
    (hD : Bound (k : ℝ)⁻¹ (side D)) (hE : Bound a E) (ha : 0 ≤ a)
    (hv : v ∈ sector C R (b.before 0)) :
    weight (B.ordered A c d mask D E v) ≤
      1024 * (n : ℝ)^2 * ((k : ℝ)⁻¹)^2 * a * weight v := by
  have hf := first_last hB hcd mask D hv
  refine (A.G.close_sum_general A.V c d hcd hA hE ha hf hBA).trans ?_
  have he := B.G.open_sum c d mask hD B.slots v
  change ∑ s ∈ B.slots, weight (B.first c d mask D v s) ≤ _ at he
  rw [← Base.sum_last _ _ hf] at he
  have hw := weight_nonneg v
  have hp := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (B.count_le hkn) (by positivity)) hw)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (A.count_le hkn) (by positivity))
    hp (weight_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp
  ring

end Location
end QuantumSwitch.Accuracy.Lower.Frame
