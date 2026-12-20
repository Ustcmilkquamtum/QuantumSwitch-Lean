import QuantumSwitch.Haar.Dual.Branch

/-!
# The holomorphic Gram scalar

The permutation trace element has one factor D plus content for each
box. This calculation uses the last-letter recursion, including the
empty partition.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ} {μ ν : YoungDiagram}

theorem cycle_zero (T : Type) [Fintype T] [DecidableEq T] :
    cycle T 0 = 1 := by
  simp [cycle, Words, Matrix.trace_one]

theorem cycle_scalar (T : Type) [Fintype T] [DecidableEq T] (hν : ν.card = n) :
    cycle T n * schur T n ν =
      (contentProduct (Fintype.card T) ν : ℂ) • schur T n ν := by
  induction n generalizing ν with
  | zero => simp [cycle_zero, bot_of_zero hν, contentProduct]
  | succ n ih =>
    apply leg.injective
    rw [map_mul, map_smul, cycle_step, ← edge_sum_left ν, Matrix.mul_sum, Finset.smul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    by_cases hb : Branch μ ν
    · obtain ⟨⟨i,j⟩,ha⟩ := hb
      have he : amp T (cycle T n) * edge T n μ ν =
          (contentProduct (Fintype.card T) μ : ℂ) • edge T n μ ν := by
        rw [edge, ← (edge_comm μ ν).eq, ← Matrix.mul_assoc, ← map_mul,
          ih (mem_shapes.mp hμ), map_smul, Matrix.smul_mul]
      rw [Matrix.mul_assoc, he, Matrix.mul_smul, edge_eigen ha, smul_smul, ha.product,
        ha.node, Complex.ofReal_mul, mul_comm]
    · rw [edge_zero hb, Matrix.mul_zero, smul_zero]

theorem product_pos (hd : μ.colLen 0 ≤ d) : 0 < contentProduct d μ := by
  have h := hook_content hd
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (specht μ))
  rw [h]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (weylR_pos hd)

theorem cycle_cancel [Nonempty T] {M N : CMatrix (Words n T)}
    (he : cycle T n * M = cycle T n * N) : M = N := by
  have hh (ν : YoungDiagram) (hv : ν ∈ shapes n) : schur T n ν * M = schur T n ν * N := by
    by_cases hd : ν.colLen 0 ≤ Fintype.card T
    · have hc : Commute (schur T n ν) (cycle T n) := by
        unfold Commute SemiconjBy cycle
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul,
          fun g => (schur_perm T n ν g).eq]
      have hs := congrArg (schur T n ν * ·) he
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, cycle_scalar T (mem_shapes.mp hv),
        Matrix.smul_mul, Matrix.smul_mul] at hs
      exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (product_pos hd).ne')) hs
    simp [height_zero (T := T) (mem_shapes.mp hv) (lt_of_not_ge hd)]
  have ht := sum_congr (s₁ := shapes n) rfl hh
  simpa only [← Matrix.sum_mul, schur_sum, Matrix.one_mul] using ht

/-- Exact Schur factor in the normalized matrix convention. -/
theorem gram_factor {n d : ℕ} (hn : μ.card = n) (hd : μ.colLen 0 ≤ d) :
    (n.factorial : ℝ) / contentProduct d μ = (specht μ : ℝ) / weyl d μ := by
  rw [div_eq_div_iff (product_pos hd).ne' (Nat.cast_ne_zero.mpr (weyl_pos hd).ne'),
    weyl_cast, hook_content hd, hn]

end QuantumSwitch.Haar.Dual
