import Accuracy.Optimal.Moderate.Fresh

/-!
# Fresh trace bounds with an unnormalized selected output

A test after selecting one stage only needs a partial-trace estimate.
All spectator coordinates, including previously selected records, are
kept in the estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S]

def collectStage (R : Type) [DecidableEq R] (k : ℕ) (d c : Bit) :
    Matrix (R × Fin k) (R × Target k) ℂ :=
  Matrix.of fun x y => if y = (x.1,stage d,c,x.2) then 1 else 0

theorem embedStage_eq (d : Bit) (M : CMatrix (R × Fin k)) :
    embedStage k d M =
      ∑ c, (collectStage R k d c)ᴴ * M * collectStage R k d c := by
  ext ⟨r,a,c,i⟩ ⟨s,b,f,j⟩
  by_cases ha : a = stage d <;> by_cases hb : b = stage d <;>
    simp [embedStage,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
      collectStage,ha,hb,ite_and,mul_ite,ite_mul,apply_ite (starRingEnd ℂ)]

theorem embedStage_overlap (d : Bit) (M : CMatrix (R × Fin k)) (v : R × Target k → ℂ) :
    (overlap v (embedStage k d M *ᵥ v)).re = ∑ c,
      (overlap (collectStage R k d c *ᵥ v) (M *ᵥ (collectStage R k d c *ᵥ v))).re := by
  rw [embedStage_eq,sum_mulVec,overlap_sum_right,Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc,← mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
    ← mulVec_mulVec]

theorem collectStage_weight (d : Bit) (v : R × Target k → ℂ) :
    ∑ c, weight (collectStage R k d c *ᵥ v) ≤ weight v := by
  have he (c : Bit) (r : R) (x : Fin k) :
      (collectStage R k d c *ᵥ v) (r,x) = v (r,stage d,c,x) := by
    simp [Matrix.mulVec,dotProduct,collectStage,ite_mul]
  simp only [weight,Fintype.sum_prod_type,he]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun r _ =>
    Finset.single_le_sum (f := fun a => ∑ c, ∑ i, ‖v (r,a,c,i)‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ (stage d))

omit [Fintype R] in
theorem traceY_one (R : Type) [DecidableEq R] (k : ℕ) :
    traceY k (1 : CMatrix (R × Pair k)) = (k : ℂ) • (1 : CMatrix (R × Fin k)) := by
  ext ⟨r,x⟩ ⟨s,y⟩
  simp [traceY, Matrix.one_apply]

theorem exposed_weight {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (d : Bit)
    (M : Matrix S (R × Pair k) ℂ) (v : R × Target k → ℂ) :
    weight (seen (exposed p V d) M *ᵥ v) =
      (k : ℝ)⁻¹ * rate p d * ∑ c,
        (overlap (collectStage R k d c *ᵥ v)
          (traceY k (Mᴴ * M) *ᵥ (collectStage R k d c *ᵥ v))).re := by
  rw [← embedStage_overlap]
  have he := congrArg Complex.re (overlap_self (seen (exposed p V d) M *ᵥ v)).symm
  rw [Complex.ofReal_re, adjoint_pair, mulVec_mulVec,exposed_gram hp,
    smul_mulVec,overlap_flip v,Complex.conj_re,overlap_smul_right] at he
  simpa [Complex.mul_re] using he

theorem exposed_bound [NeZero k] {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (d : Bit)
    (M : Matrix S (R × Pair k) ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ u : R × Fin k → ℂ, (overlap u (traceY k (Mᴴ * M) *ᵥ u)).re ≤
      k * a * weight u) :
    Bound (rate p d * a) (seen (exposed p V d) M) := by
  intro v
  have hr := rate_nonneg hp d
  rw [exposed_weight hp]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun c _ => h (collectStage R k d c *ᵥ v)))
      (show 0 ≤ (k : ℝ)⁻¹ * rate p d by positivity)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (collectStage_weight d v) (by positivity)) (by positivity)).trans ?_
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  exact le_of_eq (by field_simp)

end QuantumSwitch.Accuracy.Optimal.Moderate
