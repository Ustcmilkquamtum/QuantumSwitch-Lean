import Accuracy.Lower.Rare.Exceptions
import QuantumSwitch.Gaussian.MeanCap

/-!
# Integrated interference inequality for the rare-activation experiment
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open MeasureTheory
open QuantumSwitch.Paper.Lower.Environment (Wide)

def orbitCap : ℝ := 2560024
def rowCap : ℝ := 65536
def reverseCap : ℝ := 10000000

def reverseTerm (k n m : ℕ) (P : Probability) (ε : ℝ) :=
  reverseCap * ((m:ℝ)/(k:ℝ)^2 * P.p^2 + Real.sqrt ε + (n:ℝ)^2 * (1/2:ℝ)^k)

def lostTerm (k j : ℕ) :=
  4 * ((1/2 : ℝ)^j + 2 * (rowCap * Real.exp (-(k:ℝ))))

def Balance (k n r m j : ℕ) (P η : Probability) (τ ε : ℝ) : Prop :=
  P.p^2 * (1-η.p)^2 * (1-2*((r:ℝ)/k)^2) ≤
    (1 + 2*orbitCap) * expenseCost m P η τ ε +
    36*τ⁻¹ * (2 * (adjointCost orbitCap k r m * P.p^2)) +
    reverseCost η τ * (2 * reverseTerm k n m P ε) +
    residualCost n r η * ((n:ℝ)^2 * lostTerm k j)

variable {k n r m j : ℕ} [NeZero k] [NeZero r] (C : Protocol k n)
    (D : Positions n) (P : Probability) (N : Noise k r) (ι : ColumnMap k r)

theorem integrated {τ ε : ℝ} (h : Simulates C D ε) (hε : 0 ≤ ε) (he : ε ≤ P.p^4)
    (hη : 0 < N.η.p) (hr : 1000 ≤ r) (hk : r ≤ k)
    (hm : 0 < m) (hn : 16*n*P.p ≤ m) (hj : (j:ℝ)/r ≤ τ)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hw : Wide rowCap m r (j+1))
    (hb : ∀ (X : Sample k r) (b : Bit),
      (sample D P N ι X).reversed C b m ≤ reverseTerm k n m P ε) :
    Balance k n r m j P N.η τ ε := by
  have hr' : 2 ≤ r := by omega
  have hs : P.p*n ≤ m := by nlinarith [mul_nonneg P.nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have ho : Haar.OrbitBounds ι orbitCap :=
    Gaussian.orbit_bounds ι (by simpa using hr) (by simpa using hk)
  let y := expenseCost m P N.η τ ε
  let z := 36*τ⁻¹
  let t := reverseCost N.η τ * (2 * reverseTerm k n m P ε)
  let u := residualCost n r N.η * (n:ℝ)^2
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : 0 ≤ u := mul_nonneg residualCost_nonneg (sq_nonneg _)
  have hi := (norm_integrable ι).mul_const y
  have hi' := (residual_integrable C D P N ι m).const_mul z
  have hi'' := (allowance_integrable ι rowCap j).const_mul u
  have hx : (∫ X, signalValue P N ι X ∂distribution k r) ≤
      ∫ X, normValue ι X * y + z * residual C D P N ι m X + t +
        u * allowance ι rowCap j X ∂distribution k r := by
    refine integral_mono (signal_integrable P N ι)
      (((hi.add hi').add (integrable_const t)).add hi'') ?_
    intro X
    simp only [signal_value D P N ι X]
    refine ((sample D P N ι X).pointwise C h he hη hm hn hj ht ht').trans ?_
    rw [norm_value D P N ι X,show u = residualCost n r N.η * (n:ℝ)^2 from rfl,
      mul_assoc (residualCost n r N.η)]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact mul_le_mul_of_nonneg_left
        ((add_le_add (hb X 1) (hb X 0)).trans_eq (two_mul _).symm)
        (reverseCost_nonneg ht)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (loss_allowance C D P N ι (by unfold rowCap; norm_num) hs hw X) (sq_nonneg _))
        residualCost_nonneg
  have hi₂ : Integrable (fun X => normValue ι X * y + z * residual C D P N ι m X)
      (distribution k r) := hi.add hi'
  have hi₃ : Integrable (fun X => normValue ι X * y + z * residual C D P N ι m X + t)
      (distribution k r) := hi₂.add (integrable_const _)
  rw [integral_add hi₃ hi'',integral_add hi₂ (integrable_const t),integral_add hi hi',
    integral_mul_const,integral_const_mul,integral_const t,integral_const_mul] at hx
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hx
  refine (signal_average P N ι hr').trans (hx.trans ?_)
  rw [← mul_assoc (residualCost n r N.η)]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (norm_average ι ho) (expenseCost_nonneg ht hε))
    (mul_le_mul_of_nonneg_left (residual_average C D P N ι h he hr' ho m) hz)) le_rfl)
    (mul_le_mul_of_nonneg_left (allowance_average ι (show 65536 ≤ rowCap by exact le_rfl)
      hr hk j) hu)

end QuantumSwitch.Accuracy.Lower.Rare
