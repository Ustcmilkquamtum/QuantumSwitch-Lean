import Accuracy.Optimal.Moments.Magnitude
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # A moment bound for the actual spectral projection -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

def indicator (t x : ℝ) := if t < x then (1:ℝ) else 0

/-- Strict upper tail of a self-adjoint matrix. -/
def high (M : CMatrix H) (t : ℝ) := cfc (indicator t) M

variable {M D : CMatrix H} {b : ℝ}

theorem high_cont (f : ℝ → ℝ) (M : CMatrix H) :
    ContinuousOn f (spectrum ℝ M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

theorem high_commute (h : Commute M D) (a b : ℝ) :
    Commute (high M a) (high D b) :=
  ((h.cfc_real (indicator a)).symm.cfc_real (indicator b)).symm

theorem high_project (M : CMatrix H) (a : ℝ) : IsStarProjection (high M a) := by
  refine ⟨?_,cfc_predicate _ _⟩
  change cfc (indicator a) M * cfc (indicator a) M = _
  rw [← cfc_mul _ _ _ (high_cont _ _) (high_cont _ _)]
  congr 1
  funext x
  simp [indicator]

theorem high_bound (h : M.PosSemidef) (ht : 0 < t) (p : ℕ) :
    (t^p) • high M t ≤ M^p := by
  have ha := h.isHermitian.isSelfAdjoint
  rw [high,← cfc_const_mul _ _ _ (high_cont _ _),← cfc_pow_id (R := ℝ) M p ha]
  refine (cfc_le_iff _ _ _ (high_cont _ _) (high_cont _ _) ha).mpr ?_
  intro x hx
  have hn : 0 ≤ x := spectrum_nonneg_of_nonneg h.nonneg hx
  by_cases ht' : t < x
  · simp only [indicator,ite_eq_left ht',mul_one]
    exact pow_le_pow_left₀ ht.le ht'.le _
  simp only [indicator,ite_eq_right ht',mul_zero]
  positivity

theorem high_tail (h : M.PosSemidef) (ht : 0 < t) (hs : 0 < T)
    {v : H → ℂ} (hv : mag v ≤ 1) (hp : mag (M^k *ᵥ v) ≤ (b*T)^k) :
    weight (high M (t*T) *ᵥ v) ≤ (b/t)^k := by
  have hu : energy (M^k) v ≤ (b*T)^k :=
    (mag_energy v _).trans ((mul_le_of_le_one_left (mag_nn _) hv).trans hp)
  have he := (energy_mono (high_bound h (mul_pos ht hs) k) v).trans hu
  rw [energy_scalar] at he
  have hp' : energy (high M (t*T)) v = weight (high M (t*T) *ᵥ v) := by
    have hh := high_project M (t*T)
    rw [← energy_one (high _ _ *ᵥ v),energy_pull,Matrix.mul_one,
      show (high M (t*T))ᴴ = high M (t*T) from hh.isSelfAdjoint,hh.isIdempotentElem.eq]
  rw [hp'] at he
  refine (le_div_iff₀' (by positivity : 0 < (t*T)^k)).mpr he |>.trans_eq ?_
  rw [← div_pow,mul_div_mul_right _ _ hs.ne']


end QuantumSwitch.Accuracy.Optimal.Sectors
