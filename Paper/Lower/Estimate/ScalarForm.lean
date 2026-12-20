import Paper.Lower.Environment.Rates
import QuantumSwitch.Haar.Constants

/-!
# Finite-dimensional real inequality for the query lower bound
-/

namespace QuantumSwitch.Paper.Lower.Estimate

noncomputable section

structure Admissible (ε η τ Ctail : ℝ) (d r q j : ℕ) : Prop where
  epsilon : 0 ≤ ε
  noise_pos : 0 < η
  noise_le : η ≤ 1
  tau_pos : 0 < τ
  tau_le : τ ≤ 1
  rank : 2 ≤ r
  budget : q ≤ d^2
  width : Environment.Wide Ctail q r (j+1)
  ratio : (j : ℝ) / r ≤ 1/2

def gramCost (Cgram : ℝ) (d r : ℕ) : ℝ :=
  1 + Cgram * ((r : ℝ)/d + 1/r)

def defectCost (Corbit : ℝ) (d r q : ℕ) : ℝ :=
  Haar.errorConst Corbit * (((r : ℝ)/d)^2 + Haar.degreeCost (d*r) q q ^ 2)

def reverseCost (η : ℝ) (d q : ℕ) : ℝ :=
  18000 * (1-η)^2 / η * q / (d : ℝ)^2

def tailCost (Ctail : ℝ) (d j : ℕ) : ℝ :=
  (1/2 : ℝ)^j + 2 * Ctail * Real.exp (-(d:ℝ))

def Formula (ε η τ Cgram Ctail Corbit : ℝ) (d r q j : ℕ) : Prop :=
  (1-η)^2 * (1-2*((r : ℝ)/d)^2) - (1-(1-η)^2+2*ε) * gramCost Cgram d r ≤
    70 * ((j : ℝ)/r + τ) * (gramCost Cgram d r + defectCost Corbit d r q) +
    2 * τ⁻¹ * defectCost Corbit d r q + 32 * τ⁻¹ * reverseCost η d q +
    32 * (1 + (q : ℝ)/r)^2 * (q : ℝ)^2 * tailCost Ctail d j

end

end QuantumSwitch.Paper.Lower.Estimate
