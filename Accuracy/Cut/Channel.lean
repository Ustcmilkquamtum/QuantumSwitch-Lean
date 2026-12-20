import Accuracy.Cut.Expansion
import Accuracy.Score.Order
import QuantumSwitch.Channels.Code

/-!
# Physical extension of the score channel

Measurement of code membership is followed by the adversarial channel
on the data. The orthogonal complement passes through untouched. The
erasure symbol is allowed to lie in the data for the separate qubit test.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T) (K L : CMatrix I)

def Trial.ops (A : Trial T I) : Unit ⊕ Unit ⊕ I → CMatrix T :=
  Sum.elim (fun _ => A.data) (Sum.elim (fun _ => A.extra) A.loss)

omit [DecidableEq I] in
theorem Trial.run_eq (A : Trial T I) : A.run = MatrixMap.ofKraus A.ops := by
  apply LinearMap.ext
  intro ρ
  simp [run, erased, ops, Fintype.sum_sum_type, MatrixMap.ofKraus]

def trial : Trial T I where
  data := V.matrix * K * V.matrixᴴ
  extra := Code.perp V
  loss i := Matrix.single e i (1 : ℂ) * L * V.matrixᴴ

theorem erase_gram :
    ∑ i, ((trial V e K L).loss i)ᴴ * (trial V e K L).loss i =
      V.matrix * (Lᴴ * L) * V.matrixᴴ := by
  have h (i : I) :
      ((trial V e K L).loss i)ᴴ * (trial V e K L).loss i =
      V.matrix * Lᴴ * Matrix.single i i (1 : ℂ) * L * V.matrixᴴ := by
    simp only [trial, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_single, star_one]
    rw [← Matrix.mul_assoc V.matrix Lᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (Matrix.single i e (1 : ℂ)), Matrix.single_mul_single_same, one_mul]
  simp_rw [h]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one,
    Matrix.mul_one, Matrix.mul_assoc V.matrix]

theorem trial_gram (h : Kᴴ * K + Lᴴ * L = 1) :
    ∑ i, ((trial V e K L).ops i)ᴴ * (trial V e K L).ops i = 1 := by
  have hd : (trial V e K L).dataᴴ * (trial V e K L).data =
      V.matrix * (Kᴴ * K) * V.matrixᴴ := by
    simp only [trial, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.matrixᴴ V.matrix, V.isometry, Matrix.one_mul]
  simp only [Fintype.sum_sum_type, Trial.ops, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    hd, erase_gram]
  change _ + ((Code.perp V)ᴴ * Code.perp V + _) = _
  rw [add_left_comm, Code.perp_adjoint, Code.perp_idem, ← Matrix.add_mul,
    ← Matrix.mul_add, h, Matrix.mul_one, Code.perp, sub_add_cancel]

def channel (h : Kᴴ * K + Lᴴ * L = 1) : Channel T T where
  map := MatrixMap.ofKraus (trial V e K L).ops
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using trial_gram V e K L h
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

theorem channel_run (h : Kᴴ * K + Lᴴ * L = 1) :
    (channel V e K L h).map = (trial V e K L).run :=
  (Trial.run_eq _).symm

theorem trial_rare {b : ℝ} (hb : 0 ≤ b) (h : Lᴴ * L ≤ b • (1 : CMatrix I)) :
    Rare (T := T) (trial V e K L).erased b := by
  intro R ρ hρ
  rw [Trial.erased, Comb.kraus_memory]
  let F := (trial V e K L).loss
  have hg : ∑ i, (F i ⊗ₖ (1 : CMatrix R))ᴴ * (F i ⊗ₖ (1 : CMatrix R)) =
      (V.matrix * (Lᴴ * L) * V.matrixᴴ) ⊗ₖ (1 : CMatrix R) := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [← erase_gram V e K L]
    ext
    simp [Matrix.sum_apply, Finset.sum_mul, F]
  have ht : V.matrix * (Lᴴ * L) * V.matrixᴴ ≤ b • (1 : CMatrix T) := by
    have hw := sand_mono h V.matrix
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hw
    refine hw.trans (smul_le_smul_of_nonneg_left ?_ hb)
    rw [← sub_nonneg]
    have hp := posSemidef_self_mul_conjTranspose (Code.perp V)
    rw [Code.perp_adjoint, Code.perp_idem] at hp
    exact hp.nonneg
  have hu := kron_mono_left ht (show 0 ≤ (1 : CMatrix R) from zero_le_one)
  rw [Matrix.smul_kronecker, Matrix.one_kronecker_one] at hu
  have hh := pair_mono hu hρ.nonneg
  rw [Matrix.smul_mul, Matrix.one_mul, real_trace_smul, ← hg, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum] at hh
  simpa only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
    Matrix.trace_mul_cycle (_ ⊗ₖ _), Complex.re_sum] using hh

end QuantumSwitch.Accuracy.Cut
