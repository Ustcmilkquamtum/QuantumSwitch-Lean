import QuantumSwitch.Haar.Dual.Integral

/-!
# Dimension of the extra dual Pieri summand

Closing the common contraction kernel evaluates its exact normalized
multiplicity. A letter not used in a word witnesses faithfulness of
the left amplification even after projection to the kernel.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n d : ℕ} {μ : YoungDiagram}

theorem unused_row (x : Words n T) (a : T) (ha : ∀ i, x i ≠ a) (y : Space T n) :
    Q T n (a,x) y = (1 : CMatrix (Space T n)) (a,x) y := by
  have hz (z : Space T n) : Bell.Γ T n (a,x) z = 0 := by
    rw [Bell.Γ, Matrix.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    simp [Matrix.mul_apply, (ha i).symm]
  have h := congrArg (fun M => M (a,x) y) (Q_comp (T := T) (n := n))
  simp only [Matrix.sub_apply, Matrix.mul_apply, hz, zero_mul, sum_const_zero,
    sub_eq_zero] at h
  exact h.symm

theorem faithful (hn : n < Fintype.card T) (X : CMatrix (Words n T))
    (h : Q T n * amp T X = Q T n) : X = 1 := by
  ext x y
  have ha : ∃ a, ∀ i, x i ≠ a := by
    by_contra! hh
    have hc := Fintype.card_le_of_surjective x hh
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨a,ha⟩ := ha
  have he := congrArg (fun M => M (a,x) (a,y)) h
  rw [Matrix.mul_apply, unused_row x a ha] at he
  simp only [unused_row x a ha, ← Matrix.mul_apply, Matrix.one_mul, amp_apply] at he
  simpa [Matrix.one_apply] using he

theorem schur_algebra (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (μ : YoungDiagram) :
    schur T n μ ∈ Yoshida.algebra (Yoshida.permutations T n) :=
  Yoshida.schur _ fun U => schur_tensor μ n U.val

variable [Nonempty T]

theorem mean_pair (X A : CMatrix (Words n T))
    (h : A ∈ Yoshida.algebra (Yoshida.permutations T n)) :
    (Aᴴ * Yoshida.mean X).trace = (Aᴴ * X).trace := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact Yoshida.mean_trace X g
  | zero => simp
  | add x y _ _ ih jh =>
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, ih, jh]
  | smul a x _ ih =>
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, ih]

theorem close_gram (hn : n < Fintype.card T) :
    Yoshida.mean (close (Q T n)) * coefficient T n = 1 := by
  apply mul_eq_one_comm.mp
  apply faithful hn
  rw [← mixed_compression hn (Q T n) Q_idem, mixed_Q, Q_idem]

omit [DecidableEq T] [Nonempty T] in
theorem factor_positive (hT : Fintype.card T = d+1) (hn : n < Fintype.card T)
    (hμ : μ.card = n) : 0 < factor d μ := by
  have hh : μ.colLen 0 ≤ d := by have := colLen_le μ 0; omega
  have h := factor_ge hh le_rfl
  linarith

theorem close_scalar (hT : Fintype.card T = d+1) (hn : n < Fintype.card T) (hμ : μ.card = n) :
    Yoshida.mean (close (Q T n)) * schur T n μ =
      (factor d μ : ℂ) • schur T n μ := by
  have h := congrArg (· * schur T n μ) (close_gram hn)
  rw [Matrix.mul_assoc, fixed_scalar hT hn hμ, Matrix.mul_smul, Matrix.one_mul] at h
  have he := congrArg ((factor d μ : ℂ) • ·) h
  rwa [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (factor_positive hT hn hμ).ne')] at he

theorem dual_dimension (hT : Fintype.card T = d+1) (hn : n < Fintype.card T) (hμ : μ.card = n) :
    (Q T n * amp T (schur T n μ)).trace =
      (factor d μ : ℂ) * (weyl (Fintype.card T) μ : ℂ) * specht μ := by
  have h := mean_pair (close (Q T n)) _ (schur_algebra T n μ)
  rw [schur_adjoint] at h
  rw [← close_trace, close_right, Matrix.trace_mul_comm, ← h, Matrix.trace_mul_comm,
    close_scalar hT hn hμ, Matrix.trace_smul, schur_trace hμ, smul_eq_mul, mul_assoc]

end QuantumSwitch.Haar.Dual
