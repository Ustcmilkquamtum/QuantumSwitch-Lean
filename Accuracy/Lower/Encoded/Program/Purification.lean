import Accuracy.Lower.Encoded.Program.Reindex
import QuantumSwitch.Stinespring.Port.Pick

/-!
# Purifying parallel Choi programs in the Kraus basis
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {m : ℕ}

def amplitude (T : Type) [Fintype T] : ℂ := (Real.sqrt (Fintype.card T) : ℂ)⁻¹

omit [Nonempty T] [DecidableEq T] in
theorem amplitude_sq :
    amplitude T * conj (amplitude T) = (Fintype.card T : ℂ)⁻¹ := by
  rw [amplitude,map_inv₀,Complex.conj_ofReal,← mul_inv,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

def columns (A : Channel T T) : CMatrix (T × T) :=
  Matrix.of fun p j => amplitude T * A.kraus j p.2 p.1

theorem columns_eq (A : Channel T T) :
    columns A * (columns A)ᴴ = (Port.choiState A).matrix := by
  rw [Port.choiState_matrix,A.map_eq_ofKraus,MatrixMap.choi_ofKraus]
  ext x y
  simp only [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Matrix.vecMulVec_apply,Finset.mul_sum,
    star_mul']
  apply Finset.sum_congr rfl
  intro i _
  rw [← amplitude_sq (T := T),starRingEnd_apply]
  ring

def programCols (m : ℕ) (A : Channel T T) : CMatrix (ListReg T m) :=
  Words.tensor fun _ => columns A

theorem programCols_eq (A : Channel T T) :
    programCols m A * (programCols m A)ᴴ =
      (Words.productState (Port.choiState A) m).matrix := by
  simp only [programCols,Words.tensor_adjoint,Words.tensor_mul,columns_eq,
    Words.productState_matrix]

theorem pairCols_eq {k : ℕ} [NeZero k] (A B : Channel (Fin k) (Fin k)) :
    (programCols m A ⊗ₖ programCols m B) * (programCols m A ⊗ₖ programCols m B)ᴴ =
      (pairChoi m A B).matrix := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,programCols_eq,
    programCols_eq]
  rfl

def restScalar (A : Channel T T) (j : Fin m)
    (u v : Rest (T × T) j) : ℂ := ∏ i, columns A (u i) (v i)

theorem rest_sum (A : Channel T T) (j : Fin m) :
    ∑ u, ∑ v, restScalar A j u v * conj (restScalar A j u v) = 1 := by
  have he (x : T × T) : ∑ y, columns A x y * conj (columns A x y) =
      (Port.choiState A).matrix x x := by
    rw [← columns_eq,Matrix.mul_apply]
    rfl
  simp only [restScalar,map_prod,← Finset.prod_mul_distrib]
  have hh (u : Rest (T × T) j) :
      ∑ v : Rest (T × T) j, ∏ i, columns A (u i) (v i) * conj (columns A (u i) (v i)) =
      ∏ i, (Port.choiState A).matrix (u i) (u i) := by
    rw [← Fintype.prod_sum (fun i y => columns A (u i) y * conj (columns A (u i) y))]
    simp only [he]
  simp_rw [hh]
  rw [← Fintype.prod_sum (fun (_ : {i : Fin m // i ≠ j}) (x : T × T) =>
    (Port.choiState A).matrix x x)]
  have ht : ∑ x, (Port.choiState A).matrix x x = 1 := (Port.choiState A).trace_eq_one
  simp only [ht,Finset.prod_const_one]

def gain (A : Channel T T) (i : Tag T m) (h : ListReg T m) : ℂ :=
  amplitude T * restScalar A i.1 i.2 (restrict (T × T) i.1 h)

omit [Nonempty T] in
theorem programCols_fill (A : Channel T T) (j : Fin m) (u : Rest (T × T) j)
    (p : T × T) (h : ListReg T m) :
    programCols m A (Port.fill j p u) h = gain A ⟨j,u⟩ h * A.kraus (h j) p.2 p.1 := by
  rw [programCols,Words.tensor_entry,Port.prod_split j,Port.fill_self]
  simp only [Port.fill_rest,gain,restScalar,restrict,columns,Matrix.of_apply]
  ring

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
