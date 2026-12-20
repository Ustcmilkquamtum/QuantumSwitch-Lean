import QuantumSwitch.Haar.Dual.Stack

/-!
# Identifying the entire holomorphic part

The complement of Q is spanned by Bell arms. Contracting any one arm
removes only a selected input letter. Consequently every resulting
coefficient has exactly degree n-1 in the selected columns, without
needing an extra phase average.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K]
  {n : ℕ} (ι : K ↪ T)

def SelectedColumns (M : CMatrix (Space T n)) : Prop :=
  ∀ p b y, (¬ ∃ z : Words n K, ι ∘ z = y) → M p (b,y) = 0

omit [Fintype K] in
theorem SelectedColumns.last {M : CMatrix (Space T (n+1))} (h : SelectedColumns ι M) :
    Columns ι (M * lastPort T n) := by
  intro p y hy
  have hh (b : T) : M p (b,snoc b y) = 0 := by
    apply h
    rintro ⟨z,hz⟩
    refine hy ⟨trim z,funext fun i => ?_⟩
    simpa [trim] using congrFun hz i.castSucc
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [lastPort_snoc, mul_ite, mul_zero, Fintype.sum_ite_eq']
  exact sum_eq_zero fun b _ => by rw [show (splitEnd T n).symm (b,y) = snoc b y from rfl,
    hh, zero_mul]

omit [Fintype K] in
theorem SelectedColumns.arm {M : CMatrix (Space T (n+1))} (h : SelectedColumns ι M)
    (hc : Equivariant M) (r : Fin (n+1)) :
    Columns ι (M * Bell.arm T n r) := by
  have he : Commute M (onPorts T (n+1) (shift r)) := hc _
  rw [Bell.arm, ← Matrix.mul_assoc, he.eq, Matrix.mul_assoc]
  exact (h.last ι).left ι _

def lowerCoeff (M : CMatrix (Space T (n+1))) : CMatrix (Words n T) :=
  ∑ r, ((arm T n r)ᴴ * (Port.inverse T (n+1) * Port.inverse T (n+1))) *
    (M * arm T n r)

omit [Fintype K] in
theorem lower_columns (M : CMatrix (Space T (n+1))) (h : SelectedColumns ι M)
    (hc : Equivariant M) : Columns ι (lowerCoeff M) := by
  intro x y hy
  rw [lowerCoeff, Matrix.sum_apply]
  exact sum_eq_zero fun r _ => ((h.arm ι hc r).left ι _) x y hy

theorem coeff_split (M : CMatrix (Space T n)) (U : Frame T) :
    coeff (rho n) M U - coeff (rho n) (Q T n * M * Q T n) U =
      (Mᴴ * rho n U * (1 - Q T n)).trace := by
  have he : (Q T n * (Mᴴ * Q T n) * rho n U).trace = (Mᴴ * rho n U * Q T n).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Q T n), Matrix.mul_assoc Mᴴ,
      (Q_rho U).eq, Matrix.mul_assoc, Matrix.mul_assoc, Q_idem, ← Matrix.mul_assoc]
  rw [coeff, coeff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_star, he,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]

theorem lower_split (M : CMatrix (Space T (n+1))) :
    coeff (rho (n+1)) M - coeff (rho (n+1)) (Q T (n+1) * M * Q T (n+1)) =
      coeff (rep n) (lowerCoeff M) := by
  let V := Port.inverse T (n+1) * Port.inverse T (n+1)
  have hv : Vᴴ = V := by simp [V, Matrix.conjTranspose_mul, Port.inverse_adjoint]
  have hq : 1 - Q T (n+1) = V * Γ T (n+1) := by
    have he := congrArg Matrix.conjTranspose (Q_comp (T := T) (n := n+1))
    change (1 - Q T (n+1))ᴴ = (Γ T (n+1) * V)ᴴ at he
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q_star, Matrix.conjTranspose_mul,
      hv, (Γ_nonneg _).isHermitian.eq] at he
  funext U
  have hc : Commute (1 - Q T (n+1)) (rho (n+1) U) :=
    (Commute.one_left _).sub_left (Q_rho _)
  rw [Pi.sub_apply, coeff_split, Matrix.mul_assoc, ← hc.eq, hq, gamma_arms,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, coeff, lowerCoeff,
    Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun r _ => ?_
  change (Mᴴ * (V * (arm T n r * (arm T n r)ᴴ) * rho (n+1) U)).trace =
    (((arm T n r)ᴴ * V * (M * arm T n r))ᴴ * rep n U).trace
  rw [Matrix.mul_assoc V, Matrix.mul_assoc (arm T n r), arm_rho,
    ← Matrix.mul_assoc _ (rep n U), ← Matrix.mul_assoc V, ← Matrix.mul_assoc Mᴴ,
    Matrix.trace_mul_comm _ (arm T n r)ᴴ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hv, Matrix.mul_assoc]

theorem holomorphic (M : CMatrix (Space T n)) (h : SelectedColumns ι M) (hc : Equivariant M) :
    ∃ p : Poly T K, p.IsHomogeneous (n-1) ∧ (n = 0 → p = 0) ∧
      coeff (rho n) M - evaluate ι p = coeff (rho n) (Q T n * M * Q T n) := by
  cases n with
  | zero =>
    have he : Q T 0 = 1 := by simp [Q, Port.kernel, Γ]
    exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _,fun _ => rfl,
      funext fun U => by simp [he, evaluate]⟩
  | succ n =>
    obtain ⟨p,hp,e⟩ := (lower_columns ι M h hc).polynomial ι
    refine ⟨p,hp,by simp,?_⟩
    rw [← e, ← lower_split, sub_sub_cancel]

end QuantumSwitch.Haar.Dual
