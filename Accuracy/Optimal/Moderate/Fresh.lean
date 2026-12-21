import Accuracy.Optimal.Moderate.Decode

/-!
# The local partial trace

After the stage selection, tracing out the visible output leaves the
incoming coordinate intact and the second coordinate in the uniform state.
The formula permits arbitrary linear operations on the emitted pair and
an arbitrary spectator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S]

theorem rate_nonneg {p : ℝ} (hp : 0 ≤ p) (d : Bit) : 0 ≤ rate p d := by
  unfold rate
  split <;> positivity

def traceY (k : ℕ) (M : CMatrix (R × Pair k)) : CMatrix (R × Fin k) :=
  Matrix.of fun x y => ∑ i, M (x.1,x.2,i) (y.1,y.2,i)

def embedStage (k : ℕ) (d : Bit) (M : CMatrix (R × Fin k)) : CMatrix (R × Target k) :=
  Matrix.of fun x y =>
    if x.2.1 = stage d ∧ y.2.1 = stage d ∧ x.2.2.1 = y.2.2.1
    then M (x.1,x.2.2.2) (y.1,y.2.2.2) else 0

omit [Fintype R] in
theorem exposed_gram {p : ℝ} (hp : 0 ≤ p) (V : Basis k) (d : Bit)
    (M N : Matrix S (R × Pair k) ℂ) :
    (seen (exposed p V d) M)ᴴ * seen (exposed p V d) N =
      ((k : ℂ)⁻¹ * (rate p d : ℂ)) • embedStage k d (traceY k (Mᴴ * N)) := by
  ext ⟨r,u⟩ ⟨s,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  simp only [Matrix.conjTranspose_apply,show ∀ z : ℂ, star z = conj z from fun _ => rfl,
    exposed_seen,embedStage,Matrix.of_apply]
  by_cases hu : u.1 = stage d
  · by_cases hv : v.1 = stage d
    · simp only [ite_true,hu,hv,true_and]
      rw [tensor_pair (bell k * coeff (rate p d)) (face V d u.2.1) (face V d v.2.1)
        (fun i a => M a (r,u.2.2,i)) (fun i a => N a (s,v.2.2,i)),
        map_mul,conj_coeff,conj_bell,mul_mul_mul_comm,bell_sq,coeff_sq (rate_nonneg hp d)]
      by_cases h : u.2.1 = v.2.1
      · simp only [face_pair]
        simp [h,traceY,Matrix.mul_apply,overlap]
      · simp [face_pair,h]
    · simp [hv]
  · simp [hu]

variable [NeZero k] [DecidableEq R]

theorem stage_pullback {p : ℝ} (hp : 0 ≤ p) (G : Geometry k) (V : Basis k) (d : Bit)
    (M N : Matrix S (R × Pair k) ℂ) :
    let A := (1 : CMatrix R) ⊗ₖ G.decode d
    (seen (query G.L p V) (M * A))ᴴ * seen (query G.L p V) (N * A) =
      ((k : ℂ)⁻¹ * (rate p d : ℂ)) • embedStage k d (traceY k (Mᴴ * N)) := by
  intro A
  unfold A
  rw [decode_seen,decode_seen,exposed_gram hp]

end QuantumSwitch.Accuracy.Optimal.Moderate
