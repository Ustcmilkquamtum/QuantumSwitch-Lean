import QuantumSwitch.Haar.Dual.DualGram
import QuantumSwitch.Haar.Gap

/-!
# Matrix coefficients and their exact Haar pairing
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {n : ℕ} {μ : YoungDiagram}

def coeff (R : Frame T → CMatrix A) (M : CMatrix A) : Func T :=
  fun U => (Mᴴ * R U).trace

omit [DecidableEq A] in
theorem coeff_apply (R : Frame T → CMatrix A) (M : CMatrix A) (U : Frame T) :
    coeff R M U = ∑ j, ∑ i, conj (M i j) * R U i j := by
  simp only [coeff, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]

omit [DecidableEq A] in
theorem coeff_continuous {R : Frame T → CMatrix A}
    (hR : ∀ i j, Continuous (fun U => R U i j)) (M : CMatrix A) :
    Continuous (coeff R M) := by
  simp_rw [show coeff R M = fun U => ∑ j, ∑ i, conj (M i j) * R U i j from
    funext (coeff_apply R M)]
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hR i j)

theorem rho_continuous (i j : Space T n) :
    Continuous (fun U => rho n U i j) :=
  (continuous_subtype_val.matrix_elem i.1 j.1).star.mul
    ((Yoshida.parallel_continuous n).matrix_elem i.2 j.2)

theorem rep_continuous (i j : Words n T) :
    Continuous (fun U => rep n U i j) :=
  (Yoshida.parallel_continuous n).matrix_elem i j

variable [Nonempty T] {R : Frame T → CMatrix A} {W : CMatrix A → CMatrix A}

def Twirl (R : Frame T → CMatrix A) (W : CMatrix A → CMatrix A) : Prop :=
  ∀ M, W M = ∫ U, R U * M * (R U)ᴴ ∂unitaryHaarMeasure

theorem Twirl.entry (h : Twirl R W)
    (hi : ∀ M, Integrable (fun U => R U * M * (R U)ᴴ) unitaryHaarMeasure) (i j k l : A) :
    pairing (fun U => R U k l) (fun U => R U i j) = W (Matrix.single j l 1) i k := by
  rw [h, Yoshida.entry_integral (hi _), pairing]
  refine integral_congr_ae ?_
  filter_upwards with U
  simp [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_and, ite_mul, mul_comm]

theorem Twirl.rebuild (h : Twirl R W) (hr : ∀ i j, Continuous (fun U => R U i j))
    (hi : ∀ M, Integrable (fun U => R U * M * (R U)ᴴ) unitaryHaarMeasure)
    (M : CMatrix A) (i j : A) :
    pairing (coeff R M) (fun U => R U i j) = Dual.rebuild W M i j := by
  rw [← pairing_swap, show coeff R M = fun U => ∑ l, ∑ k, conj (M k l) * R U k l from
    funext (coeff_apply R M), pairing_sum (F := fun l U => ∑ k, conj (M k l) * R U k l) (hr i j) univ (fun l _ =>
      continuous_finsetSum _ fun k _ => continuous_const.mul (hr k l)), map_sum, rebuild_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [pairing_sum (F := fun k U => conj (M k l) * R U k l) (hr i j) univ (fun k _ => continuous_const.mul (hr k l)), map_sum,
    Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [pairing_mul, map_mul, starRingEnd_self_apply, pairing_swap, h.entry hi, mul_comm]

theorem Twirl.pair (h : Twirl R W) (hr : ∀ i j, Continuous (fun U => R U i j))
    (hi : ∀ M, Integrable (fun U => R U * M * (R U)ᴴ) unitaryHaarMeasure)
    (M N : CMatrix A) :
    pairing (coeff R M) (coeff R N) = (Nᴴ * Dual.rebuild W M).trace := by
  rw [show coeff R N = fun U => ∑ l, ∑ k, conj (N k l) * R U k l from
    funext (coeff_apply R N), pairing_sum (F := fun l U => ∑ k, conj (N k l) * R U k l) (coeff_continuous hr M) univ (fun l _ =>
      continuous_finsetSum _ fun k _ => continuous_const.mul (hr k l))]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  refine sum_congr rfl fun l _ => ?_
  rw [pairing_sum (F := fun k U => conj (N k l) * R U k l) (coeff_continuous hr M) univ (fun k _ => continuous_const.mul (hr k l))]
  exact sum_congr rfl fun k _ => by rw [pairing_mul, h.rebuild hr hi]

theorem ordinary_pair (M N : CMatrix (Words n T)) :
    pairing (coeff (rep n) M) (coeff (rep n) N) = (Nᴴ * rebuild Yoshida.mean M).trace :=
  Twirl.pair (R := rep n) (fun _ => rfl) rep_continuous Yoshida.orbit_integrable M N

theorem mixed_pair (M N : CMatrix (Space T n)) :
    pairing (coeff (rho n) M) (coeff (rho n) N) = (Nᴴ * rebuild mixed M).trace :=
  Twirl.pair (R := rho n) mixed_integral rho_continuous rho_integrable M N

end QuantumSwitch.Haar.Dual
