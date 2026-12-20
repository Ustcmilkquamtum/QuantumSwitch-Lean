import Accuracy.Lower.Encoded.Program.Failure
import Accuracy.Lower.Encoded.Program.Columns
import Accuracy.Lower.Encoded.Program.Shift

/-!
# Program-independent completion and its decoded Kraus operators
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] {K : I → Matrix X (X × H) ℂ}

def completedOps (K : I → Matrix X (X × H) ℂ) : H ⊕ I → Matrix X (X × H) ℂ :=
  Sum.elim (fun h => cut X h * failure K) K

theorem completed_effect (h : Limited 1 K) : effect (completedOps K) = 1 := by
  have he : ∑ i : H, (cut X i * failure K)ᴴ * (cut X i * failure K) =
      (failure K)ᴴ * effect (cut X (H := H)) * failure K := by
    simp only [effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [effect,Fintype.sum_sum_type]
  change (∑ i : H, (cut X i * failure K)ᴴ * (cut X i * failure K)) + effect K = 1
  rw [he,cut_iso,Matrix.mul_one,failure_self,failure_square h le_rfl,sub_add_cancel]

def completeRead (K : I → Matrix X (X × H) ℂ) (h : Limited 1 K) : Channel (X × H) X where
  map := MatrixMap.ofKraus (completedOps K)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint,effect] using completed_effect h
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

def pieces (V : CMatrix H) (K : I → Matrix X (X × H) ℂ) (p : H × I) : CMatrix X :=
  K p.2 * ProgrammedSwitch.insert X (V.col p.1)

def leftover (V : CMatrix H) (K : I → Matrix X (X × H) ℂ) (p : H × H) : CMatrix X :=
  cut X p.2 * (1 - failure K) * ProgrammedSwitch.insert X (V.col p.1)

def parallelPart (V : CMatrix H) (p : H × H) : ℂ := V p.2 p.1

theorem leftover_self (V : CMatrix H) :
    (meanOp (leftover V K) (parallelPart V))ᴴ = meanOp (leftover V K) (parallelPart V) := by
  have he : meanOp (leftover V K) (parallelPart V) =
      ∑ i, (ProgrammedSwitch.insert X (V.col i))ᴴ * (1 - failure K) *
        ProgrammedSwitch.insert X (V.col i) := by
    rw [meanOp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← cut_sum,Matrix.sum_mul,Matrix.sum_mul]
    simp only [leftover,parallelPart,Matrix.smul_mul,Matrix.col_apply]
  rw [he]
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,failure_self]

theorem leftover_size (V : CMatrix H) {σ : QIT.State H} (hV : V * Vᴴ = σ.matrix)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (h : Limited a K) :
    Limited (a^2) (leftover V K) := by
  have hf := (Limited.of_iso (cut_iso (X := X) (H := H))).pre
    (failure_remainder h ha ha') (by norm_num)
  have ht := (insert_factor (X := X) hV).sequence hf (by positivity)
  simpa only [one_mul,mul_one] using! ht

theorem complete_read_map (h : Limited 1 K) (σ : QIT.State H)
    (V : CMatrix H) (hV : V * Vᴴ = σ.matrix) :
    (Program.decode (completeRead K h) σ).map =
      MatrixMap.ofKraus (Sum.elim (shift (leftover V K) (parallelPart V)) (pieces V K)) := by
  have he (i j : H) :
      cut X j * failure K * ProgrammedSwitch.insert X (V.col i) =
        shift (leftover V K) (parallelPart V) (i,j) := by
    simp only [shift,leftover,parallelPart,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      cut_insert,Matrix.col_apply,sub_sub_cancel]
  rw [ProgrammedSwitch.decode_kraus _ (K := completedOps K) rfl σ V hV]
  apply LinearMap.ext
  intro M
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Fintype.sum_sum_type,completedOps,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,he,pieces]

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
