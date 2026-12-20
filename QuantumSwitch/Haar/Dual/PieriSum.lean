import QuantumSwitch.Haar.Dual.Pieri

/-!
# Orthogonal resolution of each parent Schur block

The zero-degree tensor power has no removable box. At positive degree,
closing the resolution with Γ gives the vacuum-port decomposition.
Faithfulness on the complement of Q turns this into an operator identity.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ} {μ ν : YoungDiagram}

theorem negative_vacuum (ν : YoungDiagram) :
    negative T 0 ν = amp T (schur T 0 ν) := by
  simp [negative, Q, Port.kernel, Γ]

theorem Q_comp_left : 1 - Q T n = (Port.inverse T n * Port.inverse T n) * Γ T n := by
  have he := congrArg Matrix.conjTranspose (Q_comp (T := T) (n := n))
  rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q_star, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Port.inverse_adjoint, (Γ_nonneg _).isHermitian.eq] at he

theorem gamma_shape (ν : YoungDiagram) : Commute (Γ T n) (amp T (schur T n ν)) := by
  change Commute (Γ T n) ((1 : CMatrix T) ⊗ₖ schur T n ν)
  rw [amplify_schur]
  exact (cut_commutes _ _ _ Γ_perm).symm

theorem mixed_shape (ν : YoungDiagram) (U : Frame T) :
    Commute (amp T (schur T n ν)) (rho n U) := by
  change Commute ((1 : CMatrix T) ⊗ₖ schur T n ν) _
  rw [amplify_schur]
  exact cut_commutes _ _ _ fun g => (rho_perm U g).symm

theorem transport_arms (μ ν : YoungDiagram) :
    transport T n μ ν =
      ∑ r, amp T (schur T (n+1) ν) * (arm T n r * schur T n μ * (arm T n r)ᴴ) := by
  rw [transport_sector, ← Matrix.mul_sum]
  congr 1
  have h (r : Fin (n+1)) (x : Space T (n+1)) (y : Words n T) :
      (assembly T n * occupiedPart T n μ) x (r,y) = (arm T n r * schur T n μ) x y := by
    rw [← mul_embed (assembly T n * occupiedPart T n μ) r x y, Matrix.mul_assoc, occupiedPart, amplify_embed, ← Matrix.mul_assoc,
      assembly_embed]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  simp only [h, Matrix.mul_apply]
  rfl

theorem positive_commute (μ ν : YoungDiagram) (U : Frame T) :
    Commute (positive T n μ ν) (rho (n+1) U) := by
  unfold positive
  apply Commute.smul_left
  rw [transport_arms]
  unfold Commute SemiconjBy
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hs : Commute (schur T n μ) (rep n U) := schur_tensor μ n U.val
  have ha : Commute (arm T n r * schur T n μ * (arm T n r)ᴴ) (rho (n+1) U) := by
    unfold Commute SemiconjBy
    rw [Matrix.mul_assoc, arm_rho, ← Matrix.mul_assoc, Matrix.mul_assoc (arm T n r),
      hs.eq, ← Matrix.mul_assoc, ← rho_arm]
    simp only [Matrix.mul_assoc]
  exact (mixed_shape ν U).mul_left ha |>.eq

variable [Nonempty T]

theorem positive_sum (hn : n < Fintype.card T) (ν : YoungDiagram) :
    ∑ μ ∈ shapes n, positive T n μ ν =
      (1 - Q T (n+1)) * amp T (schur T (n+1) ν) := by
  let S := ∑ μ ∈ shapes n, positive T n μ ν
  have h₀ : Q T (n+1) * S = 0 := by
    simp only [S, Matrix.mul_sum, Q_positive, sum_const_zero]
  have h₁ : Γ T (n+1) * S = Γ T (n+1) * amp T (schur T (n+1) ν) := by
    rw [(gamma_shape ν).eq, ← transport_sum, show S = _ from rfl, Matrix.mul_sum]
    exact sum_congr rfl fun μ hμ => gamma_positive hn (mem_shapes.mp hμ) ν
  calc
    _ = (1 - Q T (n+1)) * S := by rw [Matrix.sub_mul, Matrix.one_mul, h₀, sub_zero]
    _ = _ := by simp only [Q_comp_left, Matrix.mul_assoc, h₁]

/-- The only nonpolynomial term is the kernel summand. A zero term
is present at every diagram which cannot arise by a single removal. -/
theorem pieri_sum (hn : n < Fintype.card T) (ν : YoungDiagram) :
    negative T (n+1) ν + ∑ μ ∈ shapes n, positive T n μ ν =
      amp T (schur T (n+1) ν) := by
  rw [negative, positive_sum hn, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

open scoped Classical in
theorem pieri_filter (hn : n < Fintype.card T) (ν : YoungDiagram) :
    negative T (n+1) ν + ∑ μ ∈ (shapes n).filter (fun μ => Branch μ ν),
      positive T n μ ν = amp T (schur T (n+1) ν) := by
  classical
  rw [← pieri_sum hn ν]
  congr 1
  exact sum_subset (filter_subset _ _) (fun μ hμ hnμ =>
    positive_zero (fun hb => hnμ (mem_filter.mpr ⟨hμ,hb⟩)))

end QuantumSwitch.Haar.Dual
