import Accuracy.Optimal.Moments.Tape
import Accuracy.Lower.Frame.Euclidean
import Accuracy.Optimal.Shared.Sites
import Mathlib.Analysis.Complex.Liouville

/-! # Complex one-parameter actions and their matrix elements -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker

variable {T X Y : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

structure Flow (F : ℂ → CMatrix X) (A : CMatrix X) : Prop where
  zero : F 0 = 1
  deriv : ∀ z i j, HasDerivAt (fun w => F w i j) ((A * F z) i j) z

namespace Flow
variable {F : ℂ → CMatrix X} {A : CMatrix X}

theorem tensor_right (h : Flow F A) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Flow (fun z => F z ⊗ₖ (1 : CMatrix Y)) (A ⊗ₖ (1 : CMatrix Y)) := by
  constructor
  · rw [h.zero,Matrix.one_kronecker_one]
  intro z i j
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  exact (h.deriv z i.1 j.1).mul_const ((1 : CMatrix Y) i.2 j.2)

theorem shear (B : CMatrix T) (hb : B * B = 0) :
    Flow (fun z : ℂ => 1 + z • B) B := by
  constructor
  · simp
  intro z i j
  rw [mul_add,mul_one,Matrix.mul_smul,hb,smul_zero,add_zero]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' z).mul_const (B i j)).const_add ((1 : CMatrix T) i j)

theorem tensorPower (h : Flow F A) (n : ℕ) :
    Flow (fun z => power n (F z)) (collectiveOp n A) := by
  constructor
  · rw [h.zero,power_one]
  intro z i j
  rw [collectiveOp,Matrix.sum_mul,Matrix.sum_apply]
  have he (s : Fin n) :
      (atSite s A * power n (F z)) i j =
      (∏ t ∈ Finset.univ.erase s, F z (i t) (j t)) • (A * F z) (i s) (j s) := by
    rw [atSite,power,Words.tensor_mul,Words.tensor_entry,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),ite_eq_left rfl,smul_eq_mul,mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [ite_eq_right (Finset.mem_erase.mp ht).1,Matrix.one_mul]
  simp_rw [he,power,Words.tensor_entry]
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun t w => F w (i t) (j t))
    fun t _ => h.deriv z _ _

theorem vector (h : Flow F A) (z : ℂ) (v : X → ℂ) (i : X) :
    HasDerivAt (fun w => (F w *ᵥ v) i) ((A *ᵥ F z *ᵥ v) i) z := by
  rw [Matrix.mulVec_mulVec]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun j w => F w i j * v j)
    (A' := fun j => (A * F z) i j * v j) (fun j _ => (h.deriv z i j).mul_const _)

theorem pair (h : Flow F A) (z : ℂ) (u v : X → ℂ) :
    HasDerivAt (fun w => overlap u (F w *ᵥ v)) (overlap (Aᴴ *ᵥ u) (F z *ᵥ v)) z := by
  rw [← adjoint_pair]
  unfold overlap
  exact HasDerivAt.fun_sum fun i _ => (h.vector z v i).const_mul _

theorem iterated (h : Flow F A) (n : ℕ) (u v : X → ℂ) :
    iteratedDeriv n (fun w => overlap u (F w *ᵥ v)) 0 =
      overlap u (A ^ n *ᵥ v) := by
  induction n generalizing u with
  | zero => simp [h.zero]
  | succ n ih =>
    have hp : _root_.deriv (fun w => overlap u (F w *ᵥ v)) =
        (fun w => overlap (Aᴴ *ᵥ u) (F w *ᵥ v)) := funext fun z => (h.pair z u v).deriv
    rw [iteratedDeriv_succ',hp,ih,← adjoint_pair,Matrix.mulVec_mulVec,pow_succ']

theorem cauchy (h : Flow F A) (n : ℕ) (v : X → ℂ) {R M : ℝ}
    (hr : 0 < R) (hm : 0 ≤ M)
    (hb : ∀ z : ℂ, ‖z‖ = R → weight (F z *ᵥ v) ≤ M) :
    weight (A ^ n *ᵥ v) ≤ (n.factorial : ℝ)^2 * M / R^(2*n) := by
  let u := A ^ n *ᵥ v
  have hd : Differentiable ℂ (fun z => overlap u (F z *ᵥ v)) :=
    fun z => (h.pair z u v).differentiableAt
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := Real.sqrt (weight u) * Real.sqrt M) n hr hd.diffContOnCl
      (fun z hz => overlap_le le_rfl (hb z (by simpa using Metric.mem_sphere.mp hz)))
  rw [h.iterated,show A ^ n *ᵥ v = u from rfl,overlap_self,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)] at hc
  change weight u ≤ _
  by_cases hu : weight u = 0
  · rw [hu]; positivity
  have hs := pow_le_pow_left₀ (weight_nonneg _) hc 2
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (weight_nonneg _),Real.sq_sqrt hm,
    ← pow_mul,mul_comm n] at hs
  apply le_of_mul_le_mul_left _ ((weight_nonneg u).lt_of_ne (Ne.symm hu))
  exact (show weight u * weight u = weight u ^ 2 by ring).le.trans (hs.trans_eq (by ring))

end Flow
end QuantumSwitch.Accuracy.Optimal.Moments
