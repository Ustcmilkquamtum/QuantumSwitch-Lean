import QuantumSwitch.Haar.Dual.Pairing

/-!
# Exact orthogonal sums over Young diagrams
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {n d : ℕ} {μ : YoungDiagram}

def hs (X : CMatrix A) : ℝ := (Xᴴ * X).trace.re

omit [DecidableEq A] in
theorem hs_formula (X : CMatrix A) : hs X = ∑ j, ∑ i, ‖X i j‖ ^ 2 := by
  simp [hs, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]

omit [DecidableEq A] in
theorem hs_nonneg (X : CMatrix A) : 0 ≤ hs X := by
  rw [hs_formula]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq A] in
theorem hs_star (X : CMatrix A) : hs Xᴴ = hs X := by
  rw [hs, hs, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

omit [DecidableEq A] in
theorem gram_block {P : CMatrix A} (h : Pᴴ = P) (hp : P * P = P) (X Y : CMatrix A) :
    (P * X)ᴴ * (P * Y) = Xᴴ * (P * Y) := by
  rw [Matrix.conjTranspose_mul, h, Matrix.mul_assoc, ← Matrix.mul_assoc P, hp]

theorem hs_left {P : CMatrix A} (h : Pᴴ = P) (hp : P * P = P) (X : CMatrix A) :
    hs (P * X) ≤ hs X := by
  have h₁ : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h]
  have h₂ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp, sub_self, sub_zero]
  have hx := hs_nonneg ((1 - P) * X)
  rw [hs, gram_block h₁ h₂, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re] at hx
  rw [hs, hs, gram_block h hp]
  exact sub_nonneg.mp hx

theorem hs_compress (X : CMatrix (Space T n)) :
    hs (Q T n * X * Q T n) ≤ hs X := by
  apply le_trans _ (hs_left Q_star Q_idem X)
  rw [← hs_star, ← hs_star (Q T n * X), Matrix.conjTranspose_mul, Q_star]
  exact hs_left Q_star Q_idem _

def Symmetric (M : CMatrix (Words n T)) : Prop := ∀ g, Commute M (wires T n g)
def Equivariant (M : CMatrix (Space T n)) : Prop := ∀ g, Commute M (amp T (wires T n g))

theorem Symmetric.sector {M : CMatrix (Words n T)} (h : Symmetric M) (μ : YoungDiagram) :
    Symmetric (schur T n μ * M) := fun g => (schur_perm _ _ _ g).mul_left (h g)

theorem Equivariant.compress {M : CMatrix (Space T n)} (h : Equivariant M) :
    Equivariant (Q T n * M * Q T n) :=
  fun g => ((Q_perm g).mul_left (h g)).mul_left (Q_perm g)

theorem Equivariant.sector {M : CMatrix (Space T n)} (h : Equivariant M) (μ : YoungDiagram) :
    Equivariant (amp T (schur T n μ) * M) :=
  fun g => ((schur_perm _ _ _ g).map (amp T)).mul_left (h g)

variable [Nonempty T]

theorem ordinary_rebuild (M : CMatrix (Words n T)) (hc : Symmetric M) :
    rebuild Yoshida.mean M = ∑ μ ∈ shapes n, (weight T μ : ℂ) • (schur T n μ * M) := by
  have he : ∑ μ ∈ shapes n, schur T n μ * M = M := by
    rw [← Matrix.sum_mul, schur_sum, Matrix.one_mul]
  conv_lhs => rw [← he, rebuild_sum]
  refine sum_congr rfl fun μ hμ => ordinary _ (mem_shapes.mp hμ) (hc.sector μ) ?_
  rw [Matrix.mul_assoc, (mean_commute hc (schur_algebra _ _ _)).eq,
    ← Matrix.mul_assoc, schur_square]

theorem ordinary_inner (M N : CMatrix (Words n T)) (hc : Symmetric M) :
    pairing (coeff (rep n) M) (coeff (rep n) N) =
      ∑ μ ∈ shapes n, (weight T μ : ℂ) * ((schur T n μ * N)ᴴ * (schur T n μ * M)).trace := by
  rw [ordinary_pair, ordinary_rebuild M hc, Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [gram_block (schur_adjoint _ _ _) (schur_square _ _ _), Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

theorem ordinary_mass (M : CMatrix (Words n T)) (hc : Symmetric M) :
    mass (coeff (rep n) M) = ∑ μ ∈ shapes n, weight T μ * hs (schur T n μ * M) := by
  rw [← pairing_mass, ordinary_inner M M hc, Complex.re_sum]
  simp [hs]

theorem dual_rebuild (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (M : CMatrix (Space T n)) (hc : Equivariant M)
    (h : Q T n * M = M) (h' : M * Q T n = M) :
    rebuild mixed M =
      ∑ μ ∈ shapes n, ((weight T μ / factor d μ : ℝ) : ℂ) • (amp T (schur T n μ) * M) := by
  have he : ∑ μ ∈ shapes n, amp T (schur T n μ) * M = M := by
    rw [← Matrix.sum_mul, ← map_sum, schur_sum, map_one, Matrix.one_mul]
  conv_lhs => rw [← he, rebuild_sum]
  refine sum_congr rfl fun μ hμ => dual hT hn (mem_shapes.mp hμ) _ (hc.sector μ) ?_ ?_ ?_
  · rw [← Matrix.mul_assoc, ← map_mul, schur_square]
  · rw [← Matrix.mul_assoc, (Q_schur μ).eq, Matrix.mul_assoc, h]
  · rw [Matrix.mul_assoc, h']

theorem dual_inner (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (M N : CMatrix (Space T n)) (hc : Equivariant M)
    (h : Q T n * M = M) (h' : M * Q T n = M) :
    pairing (coeff (rho n) M) (coeff (rho n) N) =
      ∑ μ ∈ shapes n, ((weight T μ / factor d μ : ℝ) : ℂ) *
        ((amp T (schur T n μ) * N)ᴴ * (amp T (schur T n μ) * M)).trace := by
  rw [mixed_pair, dual_rebuild hT hn M hc h h', Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [gram_block (P := amp T (schur T n μ)) (by rw [amp_star, schur_adjoint])
    (by rw [← map_mul, schur_square]), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem dual_mass (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (M : CMatrix (Space T n)) (hc : Equivariant M) :
    mass (coeff (rho n) (Q T n * M * Q T n)) =
      ∑ μ ∈ shapes n, weight T μ / factor d μ *
        hs (Q T n * (amp T (schur T n μ) * M) * Q T n) := by
  rw [← pairing_mass, dual_inner hT hn _ _ (hc.compress) (by simp only [← Matrix.mul_assoc,
    Q_idem]) (by rw [Matrix.mul_assoc, Q_idem]), Complex.re_sum]
  refine sum_congr rfl fun μ _ => ?_
  have he : amp T (schur T n μ) * (Q T n * M * Q T n) = Q T n * (amp T (schur T n μ) * M) * Q T n := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (Q_schur μ).eq, Matrix.mul_assoc (Q T n)]
  rw [he]
  simp [hs]

end QuantumSwitch.Haar.Dual
