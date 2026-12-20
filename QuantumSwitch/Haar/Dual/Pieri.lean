import QuantumSwitch.Haar.Dual.Orthogonal
import QuantumSwitch.Young.Bell.Domain

/-!
# Positive and negative projections in the dual Pieri rule

The positive projection associated with μ ↗ ν is the transport of the
corresponding induced-representation sector by the Bell assembly. Its
normalization is the reciprocal of the exact Bell Gram eigenvalue.
The negative projection is the common contraction kernel in the parent
Schur summand. All operators here retain their Specht multiplicities.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

open Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
  {μ ν σ τ : YoungDiagram}

def negative (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (ν : YoungDiagram) :=
  Q T n * amp T (schur T n ν)

def transport (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)
    (μ ν : YoungDiagram) :=
  assembly T n * Bell.edge T n μ ν * (assembly T n)ᴴ

def positive (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)
    (μ ν : YoungDiagram) :=
  (Bell.level (Fintype.card T) μ ν : ℂ)⁻¹ • transport T n μ ν

theorem negative_star (ν : YoungDiagram) :
    (negative T n ν)ᴴ = negative T n ν := by
  rw [negative, Matrix.conjTranspose_mul, amp_star, schur_adjoint, Q_star, (Q_schur ν).eq]

theorem negative_idem (ν : YoungDiagram) :
    negative T n ν * negative T n ν = negative T n ν := by
  rw [negative, Matrix.mul_assoc, ← Matrix.mul_assoc (amp T (schur T n ν)), ← (Q_schur ν).eq,
    Matrix.mul_assoc (Q T n), ← map_mul, schur_square, ← Matrix.mul_assoc, Q_idem]

theorem negative_cross (h : ν ≠ τ) :
    negative T n ν * negative T n τ = 0 := by
  rw [negative, negative, Matrix.mul_assoc, ← Matrix.mul_assoc (amp T (schur T n ν)),
    ← (Q_schur ν).eq, Matrix.mul_assoc (Q T n), ← map_mul, schur_orthogonal _ _ h,
    map_zero, Matrix.mul_zero, Matrix.mul_zero]

theorem negative_commute (ν : YoungDiagram) (U : Frame T) :
    Commute (negative T n ν) (rho n U) :=
  (Q_rho U).mul_left (by
    change Commute ((1 : CMatrix T) ⊗ₖ schur T n ν) _
    rw [amplify_schur]
    exact cut_commutes _ _ _ fun g => (rho_perm U g).symm)

theorem positive_star (μ ν : YoungDiagram) :
    (positive T n μ ν)ᴴ = positive T n μ ν := by
  rw [positive, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    transport, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Bell.edge_adjoint, Matrix.mul_assoc]

theorem positive_zero (h : ¬Branch μ ν) : positive T n μ ν = 0 := by
  rw [positive, transport, Bell.edge_zero h, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

theorem assembly_schur (ν : YoungDiagram) :
    amp T (schur T (n+1) ν) * assembly T n =
      assembly T n * sector (action_unitary T n) ν := by
  change ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) * assembly T n = _
  rw [amplify_schur]
  exact cut_natural _ _ _ (lift_X _ (fun i j => assembly_action _)) _

theorem transport_sector (μ ν : YoungDiagram) :
    transport T n μ ν =
      amp T (schur T (n+1) ν) * (assembly T n * occupiedPart T n μ * (assembly T n)ᴴ) := by
  rw [transport, Bell.edge, ← Matrix.mul_assoc, ← assembly_schur]
  simp only [Matrix.mul_assoc]

theorem transport_sum (ν : YoungDiagram) :
    ∑ μ ∈ shapes n, transport T n μ ν = amp T (schur T (n+1) ν) * Γ T (n+1) := by
  simp only [transport_sector, ← Matrix.mul_sum, ← Matrix.sum_mul, occupied_sum, Matrix.mul_one,
    assembly_output]

theorem Q_assembly : Q T (n+1) * assembly T n = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (assembly T n),
    assembly_output, ← Matrix.mul_assoc, show Q T (n+1) * Γ T (n+1) = 0 from Port.kernel_mul _ _,
    Matrix.zero_mul]

theorem Q_positive (μ ν : YoungDiagram) : Q T (n+1) * positive T n μ ν = 0 := by
  rw [positive, transport, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Q_assembly,
    Matrix.zero_mul, Matrix.zero_mul, smul_zero]

theorem positive_Q (μ ν : YoungDiagram) : positive T n μ ν * Q T (n+1) = 0 := by
  simpa only [Matrix.conjTranspose_mul, positive_star, Q_star, Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose (Q_positive (n := n) (T := T) μ ν)

theorem positive_negative (μ ν τ : YoungDiagram) :
    positive T n μ ν * negative T (n+1) τ = 0 := by
  rw [negative, ← Matrix.mul_assoc, positive_Q, Matrix.zero_mul]

theorem edge_cross (h : μ ≠ σ ∨ ν ≠ τ) :
    Bell.edge T n μ ν * Bell.edge T n σ τ = 0 := by
  rw [Bell.edge, Bell.edge, Matrix.mul_assoc, ← Matrix.mul_assoc (occupiedPart T n μ),
    ← (occupied_commutes μ τ).eq, Matrix.mul_assoc (sector _ τ)]
  rcases h with h|h
  · rw [occupied_orthogonal h, Matrix.mul_zero, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, sector_orthogonal _ h, Matrix.zero_mul]

omit [DecidableEq T] in
theorem level_pos (hn : n < Fintype.card T) (hμ : μ.card = n) (hb : Branch μ ν) :
    0 < Bell.level (Fintype.card T) μ ν := by
  apply lt_of_lt_of_le _ (Bell.level_bounds _ hb).1
  have hp : (0 : ℝ) < Fintype.card T := by exact_mod_cast (show 0 < Fintype.card T by omega)
  rw [sub_pos, div_lt_one hp]
  exact_mod_cast (show μ.colLen 0 < Fintype.card T by have := colLen_le μ 0; omega)

variable [Nonempty T]

theorem gram_transport (μ ν : YoungDiagram) :
    Bell.gram T n * Bell.edge T n μ ν =
      (Bell.level (Fintype.card T) μ ν : ℂ) • Bell.edge T n μ ν := by
  rw [Bell.gram_edge]
  ext
  simp [Complex.real_smul]

theorem transport_gamma (μ ν : YoungDiagram) :
    Γ T (n+1) * transport T n μ ν =
      (Bell.level (Fintype.card T) μ ν : ℂ) • transport T n μ ν := by
  rw [← assembly_output, transport, Matrix.mul_assoc, ← Matrix.mul_assoc (assembly T n)ᴴ,
    ← Matrix.mul_assoc (assembly T n)ᴴ, ← Bell.gram, gram_transport, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]

theorem gamma_positive (hn : n < Fintype.card T) (hμ : μ.card = n) (ν : YoungDiagram) :
    Γ T (n+1) * positive T n μ ν = transport T n μ ν := by
  by_cases hb : Branch μ ν
  · rw [positive, Matrix.mul_smul, transport_gamma,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (level_pos hn hμ hb).ne')]
  · rw [positive_zero hb, transport, Bell.edge_zero hb, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.zero_mul]

theorem positive_cross (h : μ ≠ σ ∨ ν ≠ τ) :
    positive T n μ ν * positive T n σ τ = 0 := by
  rw [positive, positive, Matrix.smul_mul, Matrix.mul_smul, transport, transport]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (assembly T n)ᴴ, ← Bell.gram, ← Matrix.mul_assoc (Bell.gram T n),
    gram_transport, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (Bell.edge T n μ ν),
    edge_cross h]
  simp

theorem positive_idem (μ ν : YoungDiagram) :
    positive T n μ ν * positive T n μ ν = positive T n μ ν := by
  rw [positive, Matrix.smul_mul, Matrix.mul_smul]
  have he : transport T n μ ν * transport T n μ ν = Γ T (n+1) * transport T n μ ν := by
    rw [transport, ← assembly_output]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (assembly T n)ᴴ, ← Bell.gram, ← Matrix.mul_assoc (Bell.gram T n),
      gram_transport, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (Bell.edge T n μ ν),
      Bell.edge_square]
  rw [he, transport_gamma]
  by_cases h : (Bell.level (Fintype.card T) μ ν : ℂ) = 0
  · simp [h]
  · rw [inv_smul_smul₀ h]

end QuantumSwitch.Haar.Dual
