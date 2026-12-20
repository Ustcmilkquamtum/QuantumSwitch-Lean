import Accuracy.Lower.Sharp.Cauchy
import Accuracy.Lower.Sharp.Orders

/-!
# Differentiating the polarized ordered contraction

The ket is unnormalized and holomorphic. The bra is fixed at the
unperturbed channel. This polarization isolates exactly the Wirtinger
derivative of the ket. We retain the private operator and the visible
coordinate throughout the differentiation.
-/

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Sharp (ordered ordered_adjoint ordered_acts)
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.FirstOrder

variable {M N : ℕ} {c : SwitchCircuit Qubit M N} {ε : ℝ}

def T (t : Plan c) (p : Bit) := ordered t (early p) false

def velocity (t : Plan c) (p i : Bit) (y : CT) : t.env → ℂ :=
  tangent (fun z => t.amp p i z y)

theorem amplitude_entire (t : Plan c) (p i : Bit) (y : CT) :
    Entire (fun z => t.amp p i z y) :=
  fun k => t.differentiable_base (early p) k (p,i) y

theorem marked (t : Plan c) (p : Bit) (z : ℂ) (y : CT) :
    T t p *ᵥ t.amp p 1 z y = t.markedLine p z y :=
  ordered_acts t (early p) false (probe (early p) z) _ _

theorem shifted (t : Plan c) (p : Bit) :
    (T t p)ᴴ *ᵥ t.key p 0 = t.dualLine p := by
  rw [T, ordered_adjoint]
  exact ordered_acts t (early p) true ground _ _

theorem polarized_zero (t : Plan c) (p : Bit) (z : ℂ) :
    ∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ t.amp p 1 z y) = 0 := by
  simp only [marked]
  simpa only [Plan.amp, probe_zero] using t.ordered_zero p z

theorem polarized_derivative (t : Plan c) (p : Bit) :
    HasDerivAt (fun z => ∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ t.amp p 1 z y))
      (∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ velocity t p 1 y)) 0 := by
  apply HasDerivAt.fun_sum
  intro y _
  have hf := amplitude_entire t p 1 y
  simpa only [hf.tangent_apply, velocity] using ((hf.apply (T t p)).test_derivative (t.amp p 0 0 y))

theorem zero_derivative (t : Plan c) (p : Bit) :
    ∑ y : CT, overlap (t.amp p 0 0 y) (T t p *ᵥ velocity t p 1 y) = 0 := by
  have h := (polarized_derivative t p).deriv
  simpa only [polarized_zero, deriv_const'] using h.symm

theorem velocity_mismatch (t : Plan c) (h : c.Simulates ε) (hε : 0 ≤ ε)
    (p : Bit) (hm : 0 < number M N p) :
    weight (velocity t p 1 (p,0) - t.key p 1) ≤ (number M N p:ℝ) * allowance ε := by
  have hf := amplitude_entire t p 1 (p,0)
  have hg := amplitude_entire t p 1 (p,1)
  have he := (hf.residual hg).cauchy hm (allowance_nonneg hε)
    (fun _ hz => t.amp_residual h hε p hm hz)
  simpa only [hf.tangent_residual hg, Plan.amp_key, velocity] using he

theorem velocity_power (t : Plan c) (p : Bit) (hm : 0 < number M N p) (y : CT) :
    weight (T t p *ᵥ velocity t p 1 y) ≤ (number M N p:ℝ) * power M N := by
  have hf := amplitude_entire t p 1 y
  rw [velocity, ← hf.tangent_apply]
  apply (hf.apply _).cauchy hm (by unfold power; positivity)
  intro z hz
  rw [marked]
  exact t.mark_power p false _ _ z (gain_on_circle _ hm hz)

theorem move_velocity (t : Plan c) (p : Bit) :
    overlap (t.key p 0) (T t p *ᵥ velocity t p 1 (p,0)) =
      overlap (t.dualLine p) (velocity t p 1 (p,0)) := by
  have hf := amplitude_entire t p 1 (p,0)
  have hu := (hf.apply (T t p)).test_derivative (t.key p 0)
  rw [hf.tangent_apply] at hu
  simp only [marked, Plan.move_marked] at hu
  exact hu.unique (hf.test_derivative _)

end QuantumSwitch.Accuracy.Lower.FirstOrder
