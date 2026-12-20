import Accuracy.TwoSidedCorrection.PortSpectral
import Accuracy.TwoSidedCorrection.PortCoefficients
import Accuracy.TwoSidedCorrection.PortAction

/-!
# Schur amplitudes as port-state coefficient matrices

The support projection, its generalized inverse and the sender marginal
are kept separate. The inverse is used only for reconstructing the
projected part of the receiver encoding.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset
open Young hiding spectral
open scoped Kronecker Classical

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {d n : ℕ}
  {w z : YoungDiagram → ℝ} {ν : YoungDiagram}

def occupied (n : ℕ) (w : YoungDiagram → ℝ) :=
  (shapes n).filter (fun ν => w ν ≠ 0)

def mass (n : ℕ) (w : YoungDiagram → ℝ) := ∑ ν ∈ occupied n w, w ν ^ 2

def Family (d n : ℕ) (w : YoungDiagram → ℝ) : Prop :=
  ∀ ν ∈ occupied n w, Full d ν

theorem mem_occupied : ν ∈ occupied n w ↔ ν.card = n ∧ w ν ≠ 0 := by
  rw [occupied, mem_filter, mem_shapes]

def state (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w : YoungDiagram → ℝ) :=
  spectral (shapes n) (schur T n) (fun ν => (coeff (Fintype.card T) w ν : ℂ))

def inverse (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w : YoungDiagram → ℝ) :=
  spectral (occupied n w) (schur T n) (fun ν => (coeff (Fintype.card T) w ν : ℂ)⁻¹)

def supp (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w : YoungDiagram → ℝ) :=
  ∑ ν ∈ occupied n w, schur T n ν

theorem state_restrict :
    state T n w =
      spectral (occupied n w) (schur T n) (fun ν => (coeff (Fintype.card T) w ν : ℂ)) := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro ν hv hn
  have hz : w ν = 0 := by_contra fun he => hn (mem_filter.mpr ⟨hv,he⟩)
  simp [coeff,hz]

theorem state_adjoint : (state T n w)ᴴ = state T n w := by
  rw [state, schurSystem.spectral_adjoint]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem marginal :
    state T n w * (state T n w)ᴴ =
      spectral (occupied n w) (schur T n) (fun ν => (coeff (Fintype.card T) w ν : ℂ) ^ 2) := by
  rw [state_adjoint, state_restrict, schurSystem.spectral_mul]
  simp only [pow_two]

theorem state_norm [Nonempty T] (h : Family (Fintype.card T) n w) :
    (state T n w * (state T n w)ᴴ).trace = (mass n w : ℂ) := by
  rw [marginal, spectral, Matrix.trace_sum, mass, Complex.ofReal_sum]
  refine sum_congr rfl fun ν hv => ?_
  have hd := (h ν hv).height
  have hc : coeff (Fintype.card T) w ν ^ 2 * dimension (Fintype.card T) ν = w ν ^ 2 := by
    rw [coeff_sq _ hd, div_mul_cancel₀ _ (dimension_pos hd).ne']
  rw [Matrix.trace_smul, smul_eq_mul, schur_trace (mem_occupied.mp hv).1]
  unfold dimension at hc
  exact_mod_cast hc

theorem inverse_state (h : Family (Fintype.card T) n w) :
    inverse T n w * state T n w = supp T n w := by
  rw [inverse, state_restrict, schurSystem.spectral_mul]
  refine sum_congr rfl fun ν hv => ?_
  have hc := Complex.ofReal_ne_zero.mpr (coeff_ne (h ν hv).height (mem_occupied.mp hv).2)
  simp only [inv_mul_cancel₀ hc, one_smul]

theorem supp_adj : (supp T n w)ᴴ = supp T n w := schurSystem.sum_adjoint

theorem supp_square : supp T n w * supp T n w = supp T n w := schurSystem.sum_square

theorem inverse_support : inverse T n w * supp T n w = inverse T n w := by
  have he : supp T n w = spectral (occupied n w) (schur T n) (fun _ => 1) := by
    rw [spectral_const, one_smul, supp]
  rw [he, inverse, schurSystem.spectral_mul]
  simp only [mul_one]

theorem marginal_rotate (U : Matrix T T ℂ) :
    Commute (state T n w * (state T n w)ᴴ) (rotate U n) := by
  unfold Commute SemiconjBy
  rw [marginal, spectral, Matrix.sum_mul, Matrix.mul_sum]
  exact sum_congr rfl fun ν _ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, rotate, (schur_tensor ν n _).eq]

theorem amplify_supp :
    (1 : Matrix T T ℂ) ⊗ₖ supp T (n+1) w = ∑ ν ∈ occupied (n+1) w, sector T n ν := by
  simpa only [spectral_const, one_smul, supp] using
    (amplify (T := T) (n := n) (I := occupied (n+1) w) (fun _ => 1))

end

end QuantumSwitch.Accuracy.TwoSided.Ports
