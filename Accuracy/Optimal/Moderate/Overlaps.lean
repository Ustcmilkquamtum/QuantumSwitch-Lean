import Accuracy.Optimal.Moderate.DepthBound
import Accuracy.Optimal.Moderate.Gaussian.Result
import Accuracy.Lower.Frame.MatrixBounds
import Accuracy.Lower.Frame.Realize

/-! # The correlated metric prior and the exchanged visible tester -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

def overA (α : ℝ) (x : Draw k) : CMatrix (Pair k) :=
  Matrix.of fun r s => (α:ℂ) * (coord x 0 (s.1,r.2) * coord x 1 (r.1,s.2))

def overB (α : ℝ) (x : Draw k) : CMatrix (Pair k) :=
  Matrix.of fun r s => (α:ℂ) * (coord x 0 (r.2,s.1) * conj (coord x 2 (s.2,r.1)))

def tester (x : Draw k) : CMatrix (Pair k) :=
  Matrix.of fun m u => conj (coord x 1 m) * conj (coord x 2 u)

theorem Good.test_bound (h : Good x) (j : Fin 3) : Bound (C^2) (entry x j) :=
  (Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) (h j) _)

theorem Good.column_bound (h : Good x) (j : Fin 3) :
    weight (coord x j) ≤ k * C^2 := by
  rw [weight_prod_right]
  calc
    _ ≤ ∑ _i : Fin k, C^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := h.test_bound j (Pi.single i 1)
      have he : weight (Pi.single i (1:ℂ)) = 1 := by
        rw [weight,Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · simp
      rw [he,mul_one,Matrix.mulVec_single_one] at hi
      exact hi
    _ = _ := by simp

theorem product_test {U V : CMatrix (Fin k)} (hU : Bound (C^2) U) (hV : Bound (C^2) V) :
    Bound ((C^2)^2) (U ⊗ₖ V) := by
  have h := hU.tensor_right (Z := Fin k) |>.comp
    (hV.tensor_left (Z := Fin k)) (sq_nonneg _)
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,← sq] at h
  exact h

theorem Good.tester_bound (h : Good x) : Bound ((C^2)^2) (reshuffle (tester x)) := by
  have he : reshuffle (tester x) =
      (Matrix.of fun i j => conj (entry x 1 i j)) ⊗ₖ (Matrix.of fun i j => conj (entry x 2 i j)) := by
    ext i j
    simp [reshuffle,tester,entry]
  rw [he]
  exact product_test (h.test_bound 1).conjugate (h.test_bound 2).conjugate

theorem prior_scale {U V : CMatrix (Fin k)} (hU : Bound (C^2) U) (hV : Bound (C^2) V)
    (ha : 0 ≤ α) (hb : α*C^2 ≤ 1/2) :
    Bound ((1/2:ℝ)^2)
      ((α:ℂ) • (Matrix.of fun i j : Pair k => (U ⊗ₖ V) i j.swap)) := by
  refine (((product_test hU hV).permute (Equiv.prodComm _ _) (Equiv.refl _)).scalar
    (α:ℂ)).mono ?_
  rw [Complex.norm_real,Real.norm_of_nonneg ha,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

theorem Good.boundA (h : Good x) (ha : 0 ≤ α) (hb : α*C^2 ≤ 1/2) :
    Bound ((1/2:ℝ)^2) (reshuffle (overA α x)) := by
  have he : reshuffle (overA α x) =
      (α:ℂ) • (Matrix.of fun i j : Pair k => (entry x 1 ⊗ₖ entry x 0) i j.swap) := by
    ext i j
    simp [reshuffle,overA,entry,mul_comm]
  rw [he]
  exact prior_scale (h.test_bound 1) (h.test_bound 0) ha hb

theorem Good.boundB (h : Good x) (ha : 0 ≤ α) (hb : α*C^2 ≤ 1/2) :
    Bound ((1/2:ℝ)^2) (reshuffle (overB α x)) := by
  have he : reshuffle (overB α x) =
      (α:ℂ) • (Matrix.of fun i j : Pair k => ((entry x 2)ᴴ ⊗ₖ (entry x 0)ᵀ) i j.swap) := by
    ext i j
    simp [reshuffle,overB,entry,mul_comm]
  rw [he]
  exact prior_scale ((h.test_bound 2).adjoint (sq_nonneg _))
    ((h.test_bound 0).transpose (sq_nonneg _)) ha hb

theorem Good.physical (h : Good x) (ha : 0 ≤ α) (hb : α*C^2 ≤ 1/2) :
    ∃ G H : Geometry k, G.Z = overA α x ∧ H.Z = overB α x := by
  obtain ⟨G,hG⟩ := realise (h.boundA ha hb)
  obtain ⟨H,hH⟩ := realise (h.boundB ha hb)
  exact ⟨G,H,hG,hH⟩


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
