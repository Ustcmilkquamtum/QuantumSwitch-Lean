import Accuracy.Cut.OneCut

/-!
# The second control before a single query

The main obstruction uses a corrected-unitary experiment valid also for
several later queries. Here we check separately the Bell projection and
the purification estimate on the second control of the flag experiment.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {T : Register} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (V : ReferenceIsometry I T) {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W]

omit [Nonempty I] in
theorem code_id : code (1 : CMatrix I) = mixed I := by
  simp [code,mixed]

omit [Nonempty I] in
theorem pure_bell : pure (bell V) = inBell V 1 := by
  have he : bell V = V.matrix * ((root I : ℂ)⁻¹ • (1 : CMatrix I)) := by
    rw [bell, Matrix.mul_smul, Matrix.mul_one]
  rw [he,pure_mul,pure_ket]
  rfl

theorem bell_square : pure (bell V) * pure (bell V) = pure (bell V) := by
  rw [pure_bell,inBell]
  let U := (1 : CMatrix I) ⊗ₖ V.matrix
  have he : Uᴴ * U = 1 := by
    rw [show U = (1 : CMatrix I) ⊗ₖ V.matrix from rfl,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,V.isometry,Matrix.one_mul,Matrix.one_kronecker_one]
  have hk : (ket (1 : CMatrix I))ᴴ * ket (1 : CMatrix I) = 1 := by
    rw [ket_gram,code_id,mixed_trace,Complex.one_re,Complex.ofReal_one,one_smul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Uᴴ U,he,Matrix.mul_one,Matrix.mul_assoc _ (ket (1 : CMatrix I))ᴴ (ket (1 : CMatrix I)),
    hk,Matrix.mul_one]

def onBell (N : Sheet I Z T W) :=
  applyOut V.matrix (projection 1 (applyOut V.matrixᴴ N))

omit [Fintype Z] in
omit [Nonempty I] in
theorem onBell_hidden (N : Sheet I Z T W) :
    let Y := overlap 1 (applyOut V.matrixᴴ N)
    hidden (onBell V N) = mixed I ⊗ₖ (Y * Yᴴ) := by
  rw [onBell,applyOut_hidden,V.isometry, Matrix.transpose_one,Matrix.one_kronecker_one,
    Matrix.mul_one,projection_state,code_id]

omit [Fintype Z] in
theorem onBell_rows (N : Sheet I Z T W) :
    publicRows (onBell V N) = pure (bell V) * publicRows N := by
  have hh (M : Sheet I Z I W) :
      publicRows (projection 1 M) = projector 1 * publicRows M := flat_projection _ M
  rw [onBell,applyOut_rows,hh,applyOut_rows,pure_bell,inBell,projector,code_id,mixed_trace,
    Complex.one_re,Complex.ofReal_one,inv_one,one_smul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]

theorem onBell_error (N : Sheet I Z T W) :
    mass (N - onBell V N) = mass N - (pure (bell V) * visible N).trace.re := by
  let P := 1 - pure (bell V)
  have hp : Pᴴ = P := by
    unfold P
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      (pure_nonneg _).posSemidef.isHermitian.eq]
  have hs : P * P = P := by
    unfold P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,bell_square,sub_self,sub_zero]
  have he : publicRows (N - onBell V N) = P * publicRows N := by
    rw [show P = 1 - pure (bell V) from rfl, Matrix.sub_mul,Matrix.one_mul,← onBell_rows]
    rfl
  change (hidden _).trace.re = (hidden _).trace.re - _
  rw [hidden_trace,hidden_trace,visible,he,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle,hp,← Matrix.mul_assoc,hs,Matrix.mul_assoc]
  rw [show P = 1 - pure (bell V) from rfl, Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,
    Complex.sub_re]
  rfl

variable {J : Register} {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S}
  {c : Machine S T Ω} {D : Events T J} {ε : ℝ} {u v : T}

theorem Routes.one_bell (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (F : Trial T I) (A : Channel T T) (ha : A.map = F.run)
    (hne : u ≠ v) (hu : A.map (flag u) = flag u) (hv : A.map (flag v) = flag v) :
    1 - 16*ε ≤
      (pure (bell V) * (∑ j, visible ((D j).before F (prepare V 1)))).trace.re := by
  have hh : Close ((∑ j, visible ((D j).before F (prepare V 1))) - pure (bell V)) (4*ε) :=
    fun _ he => d.one_effect V hn h F A ha hne hu hv 1 he
  have hw := hh.data_bell V (K := 1) (opNorm_le_one_of_isometry (by simp))
  rw [← pure_bell,Matrix.mul_sub,bell_square,Matrix.trace_sub,pure_trace,Matrix.trace_mul_comm
    (bell V),bell_gram,mixed_trace] at hw
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
  rw [Complex.sub_re,Complex.one_re] at he
  linarith

theorem Routes.one_bell_error (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (F : Trial T I) (A : Channel T T) (ha : A.map = F.run)
    (hne : u ≠ v) (hu : A.map (flag u) = flag u) (hv : A.map (flag v) = flag v) :
    Real.sqrt (∑ j, mass ((D j).before F (prepare V 1) -
      onBell V ((D j).before F (prepare V 1)))) ≤ 4 * Real.sqrt ε := by
  have hw := d.one_bell V hn h F A ha hne hu hv
  simp only [onBell_error,Finset.sum_sub_distrib,← Complex.re_sum,← Matrix.trace_sum,
    ← Matrix.mul_sum]
  have hm := d.normalized V F A ha 1
  change ∑ j, mass ((D j).before F (prepare V 1)) = 1 at hm
  rw [hm]
  refine (Real.sqrt_le_sqrt (show _ ≤ 16 * ε by linarith)).trans ?_
  rw [Real.sqrt_mul (by norm_num)]
  norm_num

theorem Routes.one_bell_decoupled (d : Routes a c J D) (hn : num (other a) Ω = 1)
    (h : Simulates a c 0 ε) (F : Trial T I) (A : Channel T T) (ha : A.map = F.run)
    (hne : u ≠ v) (hu : A.map (flag u) = flag u) (hv : A.map (flag v) = flag v)
    (hε : 0 ≤ ε) (he : ε ≤ 1) :
    ∑ j, traceNorm (decouple (localState V F (D j) 1)) ≤ 48 * Real.sqrt ε := by
  let X := fun j => (D j).before F (prepare V 1)
  let Y := fun j => onBell V (X j)
  have hm : ∑ j, mass (X j) = 1 := d.normalized V F A ha 1
  have hl : Real.sqrt (∑ j, mass (X j - Y j)) ≤ 4 * Real.sqrt ε :=
    d.one_bell_error V hn h F A ha hne hu hv
  have hb := change_sum Finset.univ X (fun j => X j - Y j)
  simp only [sub_sub_cancel,hm,Real.sqrt_one,mul_one] at hb
  have hz (j : J) : decouple (Y j * (Y j)ᴴ) = 0 := by
    change decouple (hidden (onBell V (X j))) = 0
    rw [onBell_hidden,decouple_kron,center_mixed,Matrix.zero_kronecker]
  have hp (j : J) : traceNorm (decouple (localState V F (D j) 1)) ≤
      2 * traceNorm (X j * (X j)ᴴ - Y j * (Y j)ᴴ) := by
    have hh := decouple_bound (X j * (X j)ᴴ - Y j * (Y j)ᴴ)
    rw [decouple_sub,hz,sub_zero] at hh
    exact hh
  refine (Finset.sum_le_sum (fun j _ => hp j)).trans ?_
  rw [← Finset.mul_sum]
  have hw := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mass_nonneg _),mul_pow,
    Real.sq_sqrt hε] at hw
  linarith [Real.le_sqrt_of_sq_le (show ε^2 ≤ ε by nlinarith)]

end QuantumSwitch.Accuracy.Cut
