import Accuracy.Score.Energy
import QuantumSwitch.Channels.CompleteBound
import QuantumSwitch.Circuits.Comb

/-!
# Reference-first matrix convention for entangled circuit tests

A matrix X has physical rows and reference columns. Its vectorization
gives a pure input, and its reference is kept throughout any CP map.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {I X Y Z B : Type}

def vector (P : Matrix X I ℂ) : Matrix (X × I) Unit ℂ := Matrix.of fun xi _ => P xi.1 xi.2

def pure (P : Matrix X I ℂ) : CMatrix (I × X) :=
  Matrix.of fun ix jy => P ix.2 ix.1 * star (P jy.2 jy.1)

theorem pure_eq (P : Matrix X I ℂ) :
    pure P = (vector P * (vector P)ᴴ).submatrix (Equiv.prodComm I X) (Equiv.prodComm I X) := by
  ext
  simp [pure, vector, Matrix.mul_apply]

theorem pure_nonneg [Fintype I] [Fintype X] (P : Matrix X I ℂ) : 0 ≤ pure P := by
  rw [pure_eq]
  exact ((posSemidef_self_mul_conjTranspose _).submatrix _).nonneg

theorem vector_lift [Fintype X] [Fintype I] [DecidableEq I]
    (K : Matrix Y X ℂ) (P : Matrix X I ℂ) :
    (K ⊗ₖ (1 : CMatrix I)) * vector P = vector (K * P) := by
  ext ⟨y,i⟩ _
  simp [vector, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem vector_trace [Fintype X] [Fintype I] (P : Matrix X I ℂ) :
    (vector P * (vector P)ᴴ).trace = (P * Pᴴ).trace := by
  simp [vector, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

theorem pure_trace [Fintype X] [Fintype I] (P : Matrix X I ℂ) :
    (pure P).trace = (P * Pᴴ).trace := by
  simp [pure, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

variable [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def reference (L : MatrixMap X Y) (P : Matrix X I ℂ) : CMatrix (I × Y) :=
  (MatrixMap.kron L (Channel.idChannel I).map (vector P * (vector P)ᴴ)).submatrix
    (Equiv.prodComm I Y) (Equiv.prodComm I Y)

theorem reference_kraus [Fintype B] (F : B → Matrix Y X ℂ) (P : Matrix X I ℂ) :
    reference (MatrixMap.ofKraus F) P = ∑ b, pure (F b * P) := by
  have hk : MatrixMap.kron (MatrixMap.ofKraus F) (Channel.idChannel I).map =
      MatrixMap.ofKraus (fun b => F b ⊗ₖ (1 : CMatrix I)) := by
    apply MatrixMap.choi_inj
    ext ⟨⟨i,j⟩,x,y⟩ ⟨⟨k,l⟩,u,v⟩
    simp only [MatrixMap.choi, single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker,
      Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp [Matrix.sum_apply, Finset.sum_mul]
  rw [reference, hk]
  have he (K : Matrix Y X ℂ) :
      (K ⊗ₖ (1 : CMatrix I)) * (vector P * (vector P)ᴴ) * (K ⊗ₖ (1 : CMatrix I))ᴴ =
        vector (K * P) * (vector (K * P))ᴴ := by
    rw [← vector_lift, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  ext i j
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, he, pure_eq,
    Matrix.submatrix_apply, Matrix.sum_apply]

theorem reference_trace (L : MatrixMap X Y) (P : Matrix X I ℂ)
    (h : MatrixMap.IsCompletelyPositive L) :
    (reference L P).trace = (L (P * Pᴴ)).trace := by
  obtain ⟨F,rfl⟩ := MatrixMap.exists_kraus_of_choi_psd L h
  rw [reference_kraus, Matrix.trace_sum]
  simp only [pure_trace, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem reference_close {A B : Channel X Y} {ε : ℝ} (h : CompleteBound A B ε)
    (P : Matrix X I ℂ) (hp : mass P = 1) :
    traceNorm (reference A.map P - reference B.map P) ≤ 2*ε := by
  have ht : (vector P * (vector P)ᴴ).trace = 1 := by
    rw [vector_trace]
    exact Complex.ext hp (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose P).trace_nonneg).2.symm
  let ρ : State (X × I) := ⟨_, posSemidef_self_mul_conjTranspose _, ht⟩
  have hh := h I ρ
  change (1/2 : ℝ) * traceNorm (MatrixMap.kron A.map (Channel.idChannel I).map ρ.matrix -
    MatrixMap.kron B.map (Channel.idChannel I).map ρ.matrix) ≤ ε at hh
  change traceNorm ((MatrixMap.kron A.map (Channel.idChannel I).map ρ.matrix -
    MatrixMap.kron B.map (Channel.idChannel I).map ρ.matrix).submatrix
    (Equiv.prodComm I Y) (Equiv.prodComm I Y)) ≤ _
  rw [traceNorm_submatrix_equiv]
  linarith

theorem reference_sum [Fintype B] (F : B → MatrixMap X Y) (P : Matrix X I ℂ) :
    reference (∑ b, F b) P = ∑ b, reference (F b) P := by
  have he : MatrixMap.kron (∑ b, F b) (Channel.idChannel I).map =
      ∑ b, MatrixMap.kron (F b) (Channel.idChannel I).map := by
    apply MatrixMap.choi_inj
    ext ⟨⟨i,j⟩,x,y⟩ ⟨⟨k,l⟩,u,v⟩
    simp only [MatrixMap.choi, single_prod_eq_kronecker_single, LinearMap.sum_apply,
      MatrixMap.kron_apply_kronecker, Matrix.sum_apply]
    simp [Matrix.sum_apply, Finset.sum_mul]
  ext i j
  simp [reference, he, LinearMap.sum_apply, Matrix.sum_apply]

theorem reference_nonneg {L : MatrixMap X Y} (h : MatrixMap.IsCompletelyPositive L)
    (P : Matrix X I ℂ) : 0 ≤ reference L P := by
  obtain ⟨F,rfl⟩ := MatrixMap.exists_kraus_of_choi_psd L h
  rw [reference_kraus]
  exact Finset.sum_nonneg fun _ _ => pure_nonneg _

theorem reference_tp (L : Channel X Y) (P : Matrix X I ℂ) :
    (reference L.map P).trace = (P * Pᴴ).trace :=
  (reference_trace _ P L.completelyPositive).trans (L.tracePreserving _)

end QuantumSwitch.Accuracy.Cut
