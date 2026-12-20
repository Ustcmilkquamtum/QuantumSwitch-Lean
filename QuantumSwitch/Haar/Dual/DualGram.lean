import QuantumSwitch.Haar.Dual.Rebuild

/-!
# Schur orthogonality for the trace-free dual summands

The partial trace of a matrix unit in the conjugate slot links the
two Gram inverses. The additional multiplier is exactly the reciprocal
of the Weyl dimension ratio.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T]
  {n d : ℕ} {μ : YoungDiagram}

theorem close_single (W : CMatrix (Space T n)) (j : Space T n) (a : T)
    (y : Words n T) :
    close (W * Matrix.single j (a,y) 1) =
      ∑ z, W (a,z) j • Matrix.single z y 1 := by
  ext x b
  rw [close_apply, Matrix.sum_apply]
  by_cases h : b = y
  · subst b
    simp [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_and]
  · simp [Matrix.mul_apply, Ne.symm h]

theorem amp_commute {M : CMatrix (Space T n)}
    (hc : ∀ g, Commute M (amp T (wires T n g))) {B : CMatrix (Words n T)}
    (hb : B ∈ Yoshida.algebra (Yoshida.permutations T n)) : Commute M (amp T B) := by
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact hc g
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add x y _ _ ih jh => rw [map_add]; exact ih.add_right jh
  | smul a x _ ih => rw [map_smul]; exact ih.smul_right a

variable [Nonempty T]

def avg : CMatrix (Words n T) →ₗ[ℂ] CMatrix (Words n T) where
  toFun := Yoshida.mean
  map_add' M N := by
    apply cycle_cancel
    rw [Matrix.mul_add, cycle_mean, cycle_mean, cycle_mean]
    simp only [analyze, Matrix.mul_add, Matrix.trace_add, add_smul, sum_add_distrib]
  map_smul' c M := by
    apply cycle_cancel
    change cycle T n * Yoshida.mean (c • M) = cycle T n * (c • Yoshida.mean M)
    rw [Matrix.mul_smul, cycle_mean, cycle_mean]
    simp only [analyze, Matrix.mul_smul, Matrix.trace_smul, smul_assoc, Finset.smul_sum]

theorem close_kernel (W : CMatrix (Space T n)) (p j : Space T n) :
    (∑ l, amp T (Yoshida.mean (close (W * Matrix.single j l 1))) p l) =
      (amp T (kernelMean T n) * W) p j := by
  rcases p with ⟨a,x⟩
  change (∑ l, amp T (avg (close (W * Matrix.single j l 1))) (a,x) l) = _
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [amp_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq,
    close_single, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kernelMean, rebuild_apply, Matrix.mul_one, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem close_kernel_mul (W M : CMatrix (Space T n)) (i j : Space T n) :
    (∑ l : Space T n, (M * amp T (Yoshida.mean (E := T) (n := n) (close (W * Matrix.single j l 1))) : CMatrix (Space T n)) i l) =
      (M * amp T (kernelMean T n) * W) i j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  conv_lhs => arg 2; ext l; rw [Matrix.mul_apply]
  simp_rw [← close_kernel, Finset.mul_sum]
  exact sum_comm

theorem mixed_block (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (hμ : μ.card = n) (M : CMatrix (Space T n))
    (hc : ∀ g, Commute M (amp T (wires T n g)))
    (hs : amp T (schur T n μ) * M = M) (hq : Q T n * M = M) (X : CMatrix (Space T n)) :
    mixed X * M = ((factor d μ : ℂ)⁻¹) •
      (M * amp T (Yoshida.mean (close (Q T n * X)))) := by
  have he : amp T (coefficient T n) * M = ((factor d μ : ℂ)⁻¹) • M := by
    calc
      _ = amp T (coefficient T n) * (amp T (schur T n μ) * M) := by rw [hs]
      _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, fixed_scalar hT hn hμ, map_smul,
        Matrix.smul_mul, hs]
  have hx : mixed X * M = (Q T n * mixed (Q T n * X)) * M := by
    rw [mixed_Q_left, ← Matrix.mul_assoc, Q_idem, (Q_mixed X).eq, Matrix.mul_assoc, hq]
  rw [hx, mixed_compression hn _ (by rw [← Matrix.mul_assoc, Q_idem]), map_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, ← (amp_commute hc (Yoshida.mean_in_algebra _)).eq,
    ← Matrix.mul_assoc (amp T (coefficient T n)), he, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, hq]

theorem dual (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (hμ : μ.card = n) (M : CMatrix (Space T n))
    (hc : ∀ g, Commute M (amp T (wires T n g)))
    (hs : amp T (schur T n μ) * M = M) (hq : Q T n * M = M) (hq' : M * Q T n = M) :
    rebuild mixed M = ((weight T μ / factor d μ : ℝ) : ℂ) • M := by
  have hs' : M * amp T (schur T n μ) = M :=
    (amp_commute hc (schur_algebra _ _ _)).eq.trans hs
  have he : M * amp T (kernelMean T n) = (weight T μ : ℂ) • M := by
    calc
      _ = (M * amp T (schur T n μ)) * amp T (kernelMean T n) := by rw [hs']
      _ = _ := by rw [Matrix.mul_assoc, ← map_mul, kernel_scalar hμ, map_smul,
        Matrix.mul_smul, hs']
  ext i j
  simp only [rebuild_apply, mixed_block hT hn hμ M hc hs hq, Matrix.smul_apply, ← Finset.smul_sum]
  rw [close_kernel_mul, he, Matrix.smul_mul, hq', Matrix.smul_apply, smul_smul,
    Complex.ofReal_div, div_eq_mul_inv, mul_comm]

end QuantumSwitch.Haar.Dual
