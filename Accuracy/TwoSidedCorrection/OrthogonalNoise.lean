import Accuracy.TwoSidedCorrection.JointError
import QuantumSwitch.Channels.Wires
import Accuracy.TwoSidedCorrection.LocalMoments

/-!
# Kraus decomposition at a specified residual vector

Instead of choosing a basis extension, project each standard coordinate
onto the orthogonal complement. The resulting Kraus family gives the
same completely positive residual map, including all reference systems.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix hiding single
open QIT Wires Finset Program
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {α β κ R : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype R]
  [DecidableEq α] [DecidableEq β] [DecidableEq R]

def projected (V : Matrix (β × κ) α ℂ) (v : κ → ℂ) := (single β v)ᴴ * V

def noise (V : Matrix (β × κ) α ℂ) (v : κ → ℂ) (q : κ) :=
  slice V q - v q • projected V v

omit [Fintype α] [DecidableEq α] in
theorem slice_project (V : Matrix (β × κ) α ℂ) (v : κ → ℂ) :
    ∑ q, star (v q) • slice V q = projected V v := by
  ext b a
  simp [projected, Matrix.sum_apply, Matrix.mul_apply, single, Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ), ite_mul, sum_ite_irrel]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem slice_gram (V : Matrix (β × κ) α ℂ) :
    ∑ q, (slice V q)ᴴ * slice V q = Vᴴ * V := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, slice_apply,
    Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem centered_sum (D : κ → Matrix β α ℂ) (K : Matrix β α ℂ) (X : Matrix α α ℂ)
    (v : κ → ℂ) (hv : ∑ q, star (v q) * v q = 1)
    (hk : ∑ q, star (v q) • D q = K) :
    K * X * Kᴴ + (∑ q, (D q - v q • K) * X * (D q - v q • K)ᴴ) =
      ∑ q, D q * X * (D q)ᴴ := by
  have h₁ : ∑ q, v q • (D q)ᴴ = Kᴴ := by
    rw [← hk, Matrix.conjTranspose_sum]
    simp only [conjTranspose_smul, star_star]
  have h₂ : ∑ q, (v q • K) * X * (D q)ᴴ = K * X * Kᴴ := by
    calc
      _ = K * X * (∑ q, v q • (D q)ᴴ) := by
        simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      _ = _ := by rw [h₁]
  have h₃ : ∑ q, D q * X * (v q • K)ᴴ = K * X * Kᴴ := by
    calc
      _ = (∑ q, star (v q) • D q) * X * Kᴴ := by
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul]
      _ = _ := by rw [hk]
  have h₄ : ∑ q, (v q • K) * X * (v q • K)ᴴ = K * X * Kᴴ := by
    calc
      _ = (∑ q, star (v q) * v q) • (K * X * Kᴴ) := by
        rw [Finset.sum_smul]
        refine sum_congr rfl fun q _ => ?_
        rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      _ = _ := by rw [hv, one_smul]
  simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib, h₂, h₃, h₄]
  abel

omit [Fintype α] in
theorem noise_complete {V : Matrix (β × κ) α ℂ} (hV : Vᴴ * V = 1)
    {v : κ → ℂ} (hv : ∑ q, star (v q) * v q = 1) :
    (projected V v)ᴴ * projected V v + ∑ q, (noise V v q)ᴴ * noise V v q = 1 := by
  have h₁ : ∑ q, star (star (v q)) * star (v q) = 1 := by
    simpa only [star_star, mul_comm] using hv
  have h₂ : ∑ q, star (star (v q)) • (slice V q)ᴴ = (projected V v)ᴴ := by
    rw [← slice_project, Matrix.conjTranspose_sum]
    simp only [conjTranspose_smul]
  have h := centered_sum (fun q => (slice V q)ᴴ) _ 1 (fun q => star (v q)) h₁ h₂
  simpa only [Matrix.mul_one, conjTranspose_sub, conjTranspose_smul, star_star,
    conjTranspose_conjTranspose, noise, slice_gram, hV] using h

omit [DecidableEq α] in
theorem reference_noise (V : Matrix (β × κ) α ℂ) {v : κ → ℂ}
    (hv : ∑ q, star (v q) * v q = 1) (X : Matrix (α × R) (α × R) ℂ) :
    withRef R (projected V v) * X * (withRef R (projected V v))ᴴ +
      (∑ q, withRef R (noise V v q) * X * (withRef R (noise V v q))ᴴ) =
      ∑ q, withRef R (slice V q) * X * (withRef R (slice V q))ᴴ := by
  have h₁ : ∑ q, star (v q) • withRef R (slice V q) = withRef R (projected V v) := by
    rw [← slice_project]
    ext i j
    simp [withRef, Matrix.kronecker, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  have h₂ (q : κ) : withRef R (noise V v q) =
      withRef R (slice V q) - v q • withRef R (projected V v) := by
    ext i j
    simp [noise, withRef, Matrix.kronecker, sub_mul, mul_assoc]
  simp only [h₂]
  exact centered_sum _ _ X v hv h₁

end

end QuantumSwitch.Accuracy.TwoSided.Routing
