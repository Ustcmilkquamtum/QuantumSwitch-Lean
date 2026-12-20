import QuantumSwitch.Haar.Dual.Lower

/-!
# Orthogonality to degree n-1

Every ordinary coefficient in degree n-1 is itself a mixed coefficient
supported on one Bell arm. Thus the trace-free coefficient is exactly the
orthogonal residual. This statement includes the zero projection for n=0.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T K : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem Q_last : Q T (n+1) * lastPort T n = 0 := by
  ext a x
  exact congrArg (fun M => M a ((remaining T n).symm x)) (Q_insert (T := T) (Fin.last n))

variable [Nonempty T]

theorem Q_rebuild (M : CMatrix (Space T n)) (h : Q T n * M = M) :
    Q T n * rebuild mixed M = rebuild mixed M := by
  ext i j
  rw [rebuild_left, rebuild_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [(Q_mixed _).eq, Matrix.mul_assoc, h]

theorem lift_coeff (N : CMatrix (Words n T)) :
    coeff (rho (n+1)) (lastPort T n * N * (lastPort T n)ᴴ) = coeff (rep n) N := by
  funext U
  have hr := rho_last U n
  rw [coeff, coeff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm (lastPort T n),
    Matrix.mul_assoc, hr, ← Matrix.mul_assoc, Matrix.mul_assoc Nᴴ, lastPort_gram,
    Matrix.mul_one]

theorem orthogonal (M : CMatrix (Space T (n+1))) (h : Q T (n+1) * M = M)
    (N : CMatrix (Words n T)) :
    pairing (coeff (rho (n+1)) M) (coeff (rep n) N) = 0 := by
  have hz : (lastPort T n)ᴴ * Q T (n+1) = 0 := by
    simpa only [Matrix.conjTranspose_mul, Q_star, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose (Q_last (T := T) (n := n))
  rw [← lift_coeff, mixed_pair, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Q_rebuild M h, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (Q T (n+1)),
    Matrix.mul_assoc _ _ (Q T (n+1)), hz, Matrix.mul_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.trace_zero]

def DegreeProjection (ι : K ↪ T) (n : ℕ) (f : Func T) (q : Poly T K) : Prop :=
  q.IsHomogeneous (n-1) ∧ (n = 0 → q = 0) ∧
    ∀ p : Poly T K, p.IsHomogeneous (n-1) → 0 < n →
      pairing (evaluate ι p) (f - evaluate ι q) = 0

theorem projects [Fintype K] (ι : K ↪ T) (M : CMatrix (Space T n))
    (h : SelectedColumns ι M) (hc : Equivariant M) :
    ∃ q : Poly T K, DegreeProjection ι n (coeff (rho n) M) q ∧
      coeff (rho n) M - evaluate ι q = coeff (rho n) (Q T n * M * Q T n) := by
  obtain ⟨q,hq,hz,he⟩ := holomorphic ι M h hc
  refine ⟨q,⟨hq,hz,?_⟩,he⟩
  intro p hp hn
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel] at hp
    obtain ⟨N,_,hf⟩ := raw ι hp
    rw [he, ← hf, ← pairing_swap, orthogonal _ (by simp only [← Matrix.mul_assoc, Q_idem]),
      map_zero]

end QuantumSwitch.Haar.Dual
