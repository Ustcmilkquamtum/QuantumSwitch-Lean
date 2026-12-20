import Paper.Lower.Pattern.Filled
import Paper.Lower.Pattern.Filter

/-!
# A single opened experiment, unconditional and good-isometry bounds
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open Coherent (filterLog)

variable {N s m q k : ℕ} {T X L : Register} [Nonempty T] {R : Type}
  [Fintype R] [DecidableEq R] [Nonempty R] {C a : ℝ} {A : R → CMatrix T}

/-- For bad isometries take a=1. For good isometries the residual squared
weight is at most 2⁻ᵏ. -/
def TailBound (A : R → CMatrix T) (q k : ℕ) (a : ℝ) : Prop :=
  1 ≤ a ∨ ∃ C : ℝ, RowBound A C ∧ ColumnBound A C ∧
    Wide C q (Fintype.card R) (k+1) ∧ (1/2 : ℝ)^k ≤ a

omit [Nonempty T] [Nonempty R] in
theorem TailBound.nonneg (h : TailBound A q k a) : 0 ≤ a := by
  rcases h with h|⟨_,_,_,_,h⟩
  · exact zero_le_one.trans h
  · exact le_trans (by positivity) h

theorem wide_mono {r : ℕ} (hc : 0 ≤ C) (hw : Wide C q r k) (hs : s ≤ q) :
    Wide C s r k := by
  refine le_trans ?_ hw
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.mpr hs))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))) (by positivity)

variable (c : Comb T X (L.tensor T) N) (b : Base T (T × T) N)
  (z : T × X → ℂ) (l : L) (d : T × T) (ι : R ↪ T × T) {p t : Fin N}

theorem single_loss (e : Fin s ↪o Fin N) (hp : ∀ i, e i ≠ p) (ht : ∀ i, e i ≠ t)
    (he : ∀ i, b.family (e i) = embed ι A) (hs : s ≤ q)
    (hz : weight z = 1) (ha : TailBound A q k a) :
    weight (openings c b.family z p t -
      lift c ι e (window R s k) (openings c b.family z p t)) ≤ a := by
  have hv := (openings_weight c b z p t).trans hz
  rcases ha with h|⟨C,h₁,h₂,hw,hr⟩
  · exact (trivial_loss _ _ _ _).trans (hv.le.trans h)
  have hf : ∀ i, (replacedBoth b p t).family (e i) = embed ι A := by
    intro i
    simp only [replacedBoth, inserted,update_of_ne (hp i),update_of_ne (ht i),he]
  have hC : 0 ≤ C := (sq_nonneg _).trans h₂
  have h := window_loss e hf (prepared_mem c (replacedBoth b p t) z)
    h₁ h₂ (wide_mono hC hw hs)
  rw [prepared_weight,hz,mul_one] at h
  exact h.trans hr

theorem paired_loss {B : R → CMatrix T} (e : Fin s ↪o Fin N) (f : Fin m ↪o Fin N)
    (hpt : p ≠ t)
    (hep : ∀ i, e i ≠ p) (het : ∀ i, e i ≠ t)
    (hfp : ∀ i, f i ≠ p) (hft : ∀ i, f i ≠ t)
    (he : ∀ i, b.family (e i) = embed ι A) (hf : ∀ i, b.family (f i) = embed ι B)
    (hs : s ≤ q) (hm : m ≤ q) (hz : weight z = 1)
    (ha : TailBound A q k a) (hb : TailBound B q k a) :
    weight (H c b.family z l d p t -
      filterLog ι e k (filterLog ι f k (H c b.family z l d p t))) ≤ 2 * a := by
  rw [H, bras_filter c l d f hfp hft, bras_filter c l d e hep het,
    ← bras_sub, two_mul]
  refine (bras_le c l d hpt _).trans ?_
  refine (discard_two window_lift _).trans ?_
  exact add_le_add (single_loss c b z ι e hep het he hs hz ha)
    (single_loss c b z ι f hfp hft hf hm hz hb)

end

end QuantumSwitch.Paper.Lower.Pattern
