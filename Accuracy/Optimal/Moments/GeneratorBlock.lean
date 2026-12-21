import Accuracy.Optimal.Moments.Lie
import Accuracy.Score.BellSites
import QuantumSwitch.Young.Bell.Output

/-!
# The two orientations of a square generator matrix

The aligned orientation inserts a Bell pair. The other orientation is a
sum of transpositions of tensor factors. These bounds also apply to a
principal submatrix of the scalar indices.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Young Young.Bell Lower Lower.Frame
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (T : Type) [Fintype T] [DecidableEq T] (n : ℕ)

def aligned : CMatrix (T × Words n T) :=
  Matrix.of fun i j => collectiveOp n (Matrix.single i.1 j.1 (1:ℂ)) i.2 j.2

def reversed : CMatrix (T × Words n T) :=
  Matrix.of fun i j => collectiveOp n (Matrix.single j.1 i.1 (1:ℂ)) i.2 j.2

theorem aligned_eq [Nonempty T] : aligned T n = (Fintype.card T : ℂ) • Γ T n := by
  rw [Γ,Finset.smul_sum]
  simp_rw [← Score.port_one]
  ext ⟨a,u⟩ ⟨b,v⟩
  rw [aligned,Matrix.of_apply,collectiveOp,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Score.port,Matrix.sum_apply,Score.unit,Matrix.kroneckerMap_apply,Matrix.single_apply,ite_mul,ite_and]
  rfl

theorem full_cut : rowCut T n (n+1) = 1 := by
  rw [rowCut_sum,Finset.filter_eq_self.mpr,schur_sum]
  intro μ hμ
  exact (rowLen_le μ 0).trans ((mem_shapes.mp hμ).le.trans (Nat.le_succ _))

theorem aligned_norm [Nonempty T] :
    ‖aligned T n‖ ≤ Fintype.card T + (n : ℝ) := by
  have h := row_bound T n (n+1) (by omega)
  dsimp only at h
  rw [full_cut,Matrix.one_kronecker_one,one_mul,mul_one,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right] at h
  rw [aligned_eq,norm_smul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]

variable {n}

def transposition (s : Fin n) : CMatrix (T × Words n T) :=
  Matrix.of fun i j => atSite s (Matrix.single j.1 i.1 (1:ℂ)) i.2 j.2

def exchange (s : Fin n) : Equiv.Perm (T × Words n T) :=
  Equiv.mk (fun i => (i.2 s,Function.update i.2 s i.1))
    (fun i => (i.2 s,Function.update i.2 s i.1))
    (by intro i; simp) (by intro i; simp)

omit [Fintype T] in
theorem transposition_entry (s : Fin n) (i j : T × Words n T) :
    transposition T s i j = if exchange T s i = j then 1 else 0 := by
  have he : Function.update i.2 s i.1 = j.2 ↔
      i.1 = j.2 s ∧ ∀ t, t ≠ s → i.2 t = j.2 t := by
    constructor
    · intro h
      rw [← h]
      exact ⟨by simp,fun t ht => (Function.update_of_ne ht _ _).symm⟩
    rintro ⟨h,hh⟩
    funext t
    by_cases ht : t = s
    · simp [ht,h]
    rw [Function.update_of_ne ht,hh t ht]
  simp only [exchange,Equiv.coe_fn_mk,Prod.ext_iff,he,transposition,Matrix.of_apply,
    atSite_entry,Matrix.single_apply]
  by_cases h : i.1 = j.2 s <;> by_cases e : i.2 s = j.1 <;> simp [h,e,Ne.symm]

theorem transposition_norm [Nonempty T] (s : Fin n) : ‖transposition T s‖ = 1 := by
  have he : (transposition T s)ᴴ * transposition T s = 1 := by
    ext i j
    rw [Matrix.mul_apply,← (exchange T s).symm.sum_comp]
    simp [Matrix.conjTranspose_apply,transposition_entry,Matrix.one_apply,eq_comm]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (transposition T s)
  rw [he,norm_one] at h
  nlinarith [norm_nonneg (transposition T s)]

theorem reversed_norm [Nonempty T] (n : ℕ) : ‖reversed T n‖ ≤ (n : ℝ) := by
  have h : reversed T n = ∑ s : Fin n, transposition T s := by
    ext i j
    simp [reversed,transposition,collectiveOp,Matrix.sum_apply]
  rw [h]
  exact (norm_sum_le _ _).trans_eq (by simp [transposition_norm])

end QuantumSwitch.Accuracy.Optimal.Moments
