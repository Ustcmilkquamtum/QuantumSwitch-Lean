import Accuracy.Optimal.Moments.PayAll

/-! # An integrated estimate for the selected column before compression -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {R : CMatrix (Tape k q)} {s : Finset (Vec (Fin k))}

def pickedCost {P : Chain k q} (K : P.Choice) (c e : Bit) (ξ : Packed L k q P.Last)
    (x : Sample k) := K.pricedColumn c e (outcome c e false x) (observed ξ x)

namespace Chain.DataBounds
variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
  {ξ : Packed L k q P.Last}
include h

theorem charges (hb : 0 ≤ B) (hR : Rᴴ = R) (hR' : R*R = R)
    (hl : SufficientLoad k q) (ho : OrderBudget A k m) (hne : c ≠ e)
    (ht : Tracks a P.run ξ) (hr : ∀ u, Ready (mix u L q) (width A (load q k)) (exponent A) ξ)
    (hu : weight (leftover R ξ) ≤ Real.exp (-(k*load q k)))
    (p : Panel k (width A (load q k))) (hs : TestNet s) (hc : s.card ≤ 9^(2*k)) :
    Charge (totalBill ξ A B p c e m R s) (allCost A B*(q:ℝ)^2) := by
  let v : Fin k → ℂ := Pi.single 0 1
  have hv : weight v = 1 := by simp [v,weight,Pi.single_apply,apply_ite norm]
  have hf := (hr (directions c hv hv)).fit
  have hg := hf.ordinary h.large hb h.full p
  have hj := hf.discarded h.large hl p hR hR' hu ho.trimmed
  have h₁ := (h.net hs hc ho hne ht hr).times (by norm_num : (0:ℝ) ≤ 4)
  apply (((hg.add hj).add h₁).times (by norm_num : (0:ℝ) ≤ 4)).pay
  exact le_of_eq (by unfold allCost; ring)

theorem paid_integral (K : P.Choice) (hi : Interpolates R B) (hb : 0 ≤ B)
    (hR : Rᴴ = R) (hR' : R*R = R) (hl : SufficientLoad k q) (ho : OrderBudget A k m)
    (hne : c ≠ e) (ht : Tracks a P.run ξ)
    (hr : ∀ u, Ready (mix u L q) (width A (load q k)) (exponent A) ξ)
    (hu : weight (leftover R ξ) ≤ Real.exp (-(k*load q k))) :
    (∫ x, pickedCost K c e ξ x ∂standard (Data k × Data k)) ≤ allCost A B*(q:ℝ)^2 := by
  obtain ⟨p⟩ := Panel.exists_panel k (zero_lt_one.trans_le h.width_bound)
  obtain ⟨s,hs,hc⟩ := Gaussian.vec_net (Fin k)
  rw [Fintype.card_fin] at hc
  have hh := h.charges hb hR hR' hl ho hne ht hr hu p hs hc
  have hq : 1 ≤ (q:ℝ) := by
    have h₀ : 0 < q := by exact_mod_cast h.budget_positive
    exact_mod_cast h₀
  have hn (x : Sample k) : 0 ≤ pickedCost K c e ξ x :=
    Finset.sum_nonneg fun _ _ => Column.mass_nonneg _ _ _
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hn) hh.int
    (Filter.Eventually.of_forall (K.pay_all hi h.large hb hR hR' hq h.full ho hne hs ξ p))).trans
    hh.bound

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
