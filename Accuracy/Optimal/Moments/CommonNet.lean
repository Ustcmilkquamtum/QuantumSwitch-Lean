import Accuracy.Optimal.Moments.BundleMeasure
import Accuracy.Optimal.Moments.BundleNet

/-! # Summing outcomes after taking a single finite net -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {F : Type} [Fintype F] [DecidableEq F]
  {T : ℝ} {R : CMatrix (Tape k q)} {s : Finset (Vec (Fin k))}

theorem levelPrice_nn (k q m : ℕ) : 0 ≤ levelPrice k q m := by unfold levelPrice; positivity

namespace Chain.Choice
variable {P : Chain k q} (K : P.Choice)

def pricedColumn (c e : Bit) (Z : CMatrix (Fin k)) (ξ : P.Last × F × Tape k q → ℂ) :=
  ∑ z, Column.mass (bundle q (K.dest z) F c e (K.dir z) Z) 1 (K.pick z ξ)

theorem common (h : Interpolates R B) (hb : 0 ≤ B) (hR : Rᴴ = R)
    (hR' : R*R = R) (hq : 1 ≤ (q:ℝ)) (ht : 1 ≤ T) (hm : m ≤ k) (hne : c ≠ e)
    (hs : TestNet s) (Z : CMatrix (Fin k)) (ξ : P.Last × F × Tape k q → ℂ) :
    K.pricedColumn c e Z ξ ≤ 4 * (
      2*terminal q (T+B) ‖Z‖ * weight ξ +
      levelPrice k q m * ‖Z‖^2 * weight (leftover (X := P.Last) R ξ) +
      4*((∑ t ∈ s, Column.mass (bundle q P.Last F c e (reflect t) Z) (m+1) ξ) /
        (T*(q:ℝ)^2)^m)) := by
  have ht' := zero_lt_one.trans_le ht
  have hh := levelPrice_nn k q m
  have h₀ := terminal_nn (q := q) (show 0 ≤ T+B by positivity) ‖Z‖
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    h.net hb hR hR' hq ht hm hne hs (K.unit z) Z (K.pick z ξ)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_div,Finset.sum_comm (t := s)]
  gcongr
  · exact K.pick_weight _
  · exact K.pick_tail _ _
  exact K.pick_mass _ _ _ _ _ _

end Chain.Choice

end QuantumSwitch.Accuracy.Optimal.Moments
