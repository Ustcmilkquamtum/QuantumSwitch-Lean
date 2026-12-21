import Accuracy.Optimal.Moments.Fourier

/-! # A reusable bound for projections and all their derivative descendants -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

variable {H : Type} [Fintype H] [DecidableEq H] {C : Couple k H}
  {c e : Bit} {hl : 1 ≤ ℓ} {v : X × H → ℂ} {W : ℝ}

def WordControl (C : Couple k H) (hl : 1 ≤ ℓ) (c e : Bit) (m : ℕ) (W : ℝ)
    (v : X × H → ℂ) : Prop :=
  ∀ {Y : Register} {p j : ℕ} {b : ℝ} {T : Op H Y X}, p+j ≤ m →
    Product (C.alphabet hl) p b T →
    mag (T *ᵥ orbit (C.paired c e) v j) ≤ b*sizeScale k ℓ^j*W

def enlargement (A : ℝ) := 4096*A*constantRate A
def headroom (A : ℝ) := (constantRate A*enlargement A)*factor A

theorem enlargement_ge (ha : 1 ≤ A) : 1 ≤ enlargement A :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha)
    (constantRate_ge ha)

theorem headroom_ge (ha : 1 ≤ A) : 1 ≤ headroom A :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (constantRate_ge ha) (enlargement_ge ha)) (factor_ge ha)

theorem orient_price (ha : 1 ≤ A) (hh : 1 ≤ ℓ) {p j : ℕ} (hm : p+j ≤ m)
    {b : ℝ} (hb : 0 ≤ b) :
    b*(constantRate A^p*factor A^m) / strength k ℓ A (constantRate A)^j ≤
      b*sizeScale k ℓ^j*headroom A^m := by
  have h₁ := constantRate_ge ha
  have h₂ := enlargement_ge ha
  have h₃ := factor_ge ha
  have h₄ := sizeScale_pos (k := k) hh
  change b*(constantRate A^p*factor A^m) / (1/(enlargement A*sizeScale k ℓ))^j ≤ _
  rw [one_div,inv_pow,div_inv_eq_mul,headroom,mul_pow,mul_pow,mul_pow]
  calc
    _ = b*sizeScale k ℓ^j * (constantRate A^p * enlargement A^j * factor A^m) := by ring
    _ ≤ _ := by gcongr <;> omega

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem words (u : Axes k) (hm : 0 < m) (hw : window A*m ≤ k)
    (hne : c ≠ e) {v : Packed L k q P.Last} (ht : Tracks a P.run v)
    (hr : Ready (mix u L q) (width A (load q k)) (exponent A) v) :
    WordControl (mix u L q) h.width_bound c e m (headroom A^m) v := by
  intro Y p j b T h₀ hT
  have hd := constantRate_ge h.large
  refine le_trans ?_ (orient_price h.large h.width_bound h₀ hT.pos)
  apply recover (hb := strength_pos h.width_bound h.large hd)
  intro z hz
  have sc := h.scale (order_pair h.large hw).2.2 hz
  have hv := hr.prepared h.width_bound (u.jointProbes q _ h.width_bound (L.law _))
    rfl (exponent_nn h.large) (order_pair h.large hw).2.2 hne sc.phase_bound
  refine ((hv.level p (by omega) j (Or.inr h₀)).apply hT).trans ?_
  apply mul_le_mul_of_nonneg_left _ hT.pos
  exact mul_le_mul (radius_le k p (zero_le_one.trans hd))
    (h.endpoint_cost u hm hw hne hz ht) hv.nn (pow_nonneg (zero_le_one.trans hd) _)

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
