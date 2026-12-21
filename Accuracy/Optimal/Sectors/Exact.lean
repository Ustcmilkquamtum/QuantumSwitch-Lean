import Accuracy.Optimal.Sectors.Generators
import Accuracy.Optimal.Sectors.Carry

/-! # All tails as strict spectral projections in Haar norm -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

/-- The same coefficient vector works for every pair of directions,
every orientation and every cutoff. A vector after a cutoff also
represents a holomorphic field in this realization. -/
def SpectralBound [NeZero k] (c C t₀ T : ℝ) (f : FrameFn k n X) : Prop :=
  ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k n X),
    Tracks a f v ∧ sizeField f = weight v ∧ weight v ≤ 1 ∧
    ∀ u : Axes k,
      (∀ p, (measure u L n X p).IsHermitian) ∧
      (∀ p r, Commute (measure u L n X p) (measure u L n X r)) ∧
      (∀ p r x y, Commute (high (measure u L n X p) x) (high (measure u L n X r) y)) ∧
      (∀ p x, 0 ≤ x → ∃ g : FrameFn k n X,
        Tracks a g (high (measure u L n X p) x *ᵥ v) ∧
        sizeField g = weight (high (measure u L n X p) x *ᵥ v)) ∧
      energy (cfc (fun x : ℝ => Real.exp (c*x)) (measure u L n X .count)) v ≤
        Real.exp (C*(k*T)) ∧
      ∀ t : ℝ, t₀ ≤ t →
        weight (high (measure u L n X .row) (t*k*T) *ᵥ v) ≤ C*Real.exp (-c*t*k*T) ∧
        ∀ (s : Bool) (i j : Bit) (hne : i ≠ j),
          let r := t*(if s then (k:ℝ)^3*T else (k:ℝ)^2*T)
          weight (high (measure u L n X (.block s i j hne)) r *ᵥ v) +
          weight (high (measure u L n X (.block s j i hne.symm)) r *ᵥ v) ≤ (C/t)^k

theorem Supports.spectral [NeZero k] {f : FrameFn k n X} (h : Supports f A T) :
    SpectralBound (small A) (large A) (threshold A) T f := by
  obtain ⟨F,rfl,hF⟩ := h
  obtain ⟨L,a,v,hv,hu⟩ := hF.sectors
  have hw : weight v ≤ 1 := by
    rw [← hv.size]
    exact mean_weight_le _ hF.weight
  refine ⟨L,a,v,hv,hv.size,hw,fun u => ⟨measure_self _ _ _ _,measure_commute _ _ _ _,
    high_pair _ _ _ _,fun p _ hx => high_size u p hx hv,(hu u).count,?_⟩⟩
  intro t ht
  constructor
  · have ht' : 64 ≤ t := (constants hF.large).2.2.2.2.2.1.trans ht
    have hp : 0 < t := by linarith only [ht']
    have hT := zero_lt_one.trans_le hF.full
    rw [measure,high_firstRow _ _ _ _ (by positivity)]
    exact (hu u).row t ht
  exact fun s i j hij => (hu u).squares t ht s i j hij

end QuantumSwitch.Accuracy.Optimal.Sectors
