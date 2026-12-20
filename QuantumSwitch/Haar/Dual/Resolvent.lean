import QuantumSwitch.Haar.Dual.Gram
import QuantumSwitch.Haar.Dual.Weights

/-!
# The resolvent of D plus the last Jucys--Murphy operator

The ambient alphabet T may have more than D letters. This permits a
second evaluation of the same group-algebra expression on T with one
extra label, tracking exactly the permutations fixing the last position.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ} {μ ν : YoungDiagram}

def inverse (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) :
    CMatrix (Words (n+1) T) :=
  ∑ μ ∈ shapes n, ∑ ν ∈ shapes (n+1),
    ((d : ℂ) + ((Young.total ν - Young.total μ : ℤ) : ℂ))⁻¹ •
      (schur T (n+1) ν * sector (wires_unitary T (n+1)).subgroup μ)

theorem inverse_algebra (T : Type) [Fintype T] [DecidableEq T] (n d : ℕ) :
    inverse T n d ∈ Yoshida.algebra (Yoshida.permutations T (n+1)) := by
  apply Yoshida.schur
  intro U
  let M := (Yoshida.parallelUnitary (n+1) U).val
  have hm (g) : Commute M (wires T (n+1) g) := (Yoshida.perm_tensor_commute g U.val).symm
  have ha (ν) : Commute (schur T (n+1) ν) M := cut_commutes _ _ _ hm
  have hb (μ) : Commute (sector (wires_unitary T (n+1)).subgroup μ) M :=
    cut_commutes _ _ _ fun g => hm (fixLast n g)
  change _ * M = M * _
  simp only [inverse, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ =>
    congrArg (_ • ·) ((ha ν).mul_left (hb μ)).eq

theorem inverse_block (hμ : μ.card = n) (d : ℕ) :
    leg (inverse T n d) * amp T (schur T n μ) =
      ∑ ν ∈ shapes (n+1),
        ((d : ℂ) + ((Young.total ν - Young.total μ : ℤ) : ℂ))⁻¹ • edge T n μ ν := by
  simp only [inverse, map_sum, map_smul, map_mul, leg_subgroup, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_assoc]
  simp only [← map_mul (amp T)]
  rw [sum_eq_single_of_mem μ (mem_shapes.mpr hμ)]
  · simp only [schur_square, edge]
  · intro ν' _ h
    simp only [schur_orthogonal _ _ h, map_zero, Matrix.mul_zero, smul_zero, sum_const_zero]

theorem inverse_rows (hμ : μ.card = n) {k : ℕ} (hk : μ.colLen 0 ≤ k) (d : ℕ) :
    leg (inverse T n d) * amp T (schur T n μ) =
      ∑ i ∈ higher μ k, (((d : ℝ) + node μ i : ℝ) : ℂ)⁻¹ • edge T n μ (grow μ i) := by
  rw [inverse_block hμ, ← sum_higher hμ hk
    (fun ν => ((d : ℂ) + ((Young.total ν - Young.total μ : ℤ) : ℂ))⁻¹ • edge T n μ ν)
    (fun _ hn => by rw [edge_zero hn, smul_zero])]
  refine sum_congr rfl fun i hi => ?_
  rw [← (add_grow ((mem_higher hk).mp hi)).node, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_intCast]

theorem inverse_right (hd : n < d) :
    offset T n d * inverse T n d = 1 := by
  apply leg.injective
  rw [map_mul, map_one]
  have hb (μ : YoungDiagram) (hμ : μ ∈ shapes n) :
      leg (offset T n d) * leg (inverse T n d) * amp T (schur T n μ) =
        amp T (schur T n μ) := by
    have hn := mem_shapes.mp hμ
    have hk : μ.colLen 0 ≤ μ.card := colLen_le μ 0
    rw [Matrix.mul_assoc, inverse_rows hn hk, Matrix.mul_sum]
    conv_rhs =>
      rw [← edge_sum (n := n), ← sum_higher hn hk (edge T n μ)
        (fun _ h => edge_zero h)]
    refine sum_congr rfl fun i hi => ?_
    have hu := (mem_higher hk).mp hi
    have hp := node_pos μ (show i < d by have := hu.le; omega)
    rw [Matrix.mul_smul, edge_eigen (add_grow hu),
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have he := sum_congr (s₁ := shapes n) rfl hb
  simpa only [← Matrix.mul_sum, ← map_sum, schur_sum, map_one, Matrix.mul_one] using he

theorem inverse_left (hd : n < d) :
    inverse T n d * offset T n d = 1 :=
  mul_eq_one_comm.mp (inverse_right hd)

end QuantumSwitch.Haar.Dual
