import Accuracy.Optimal.Shared.ColumnSite

/-! # Aligned matrix units with a trailing spectator register -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
open Young Young.Bell Lower Moments

variable {T W D : Type} {n : ℕ}

def join3 (A : CMatrix (T × W)) (B : CMatrix D) : CMatrix (T × W × D) :=
  (A ⊗ₖ B).submatrix (Equiv.prodAssoc T W D).symm (Equiv.prodAssoc T W D).symm

theorem join3_entry (A : CMatrix (T × W)) (B : CMatrix D)
    (x y : T × W × D) :
    join3 A B x y = A (x.1,x.2.1) (y.1,y.2.1) * B x.2.2 y.2.2 := rfl

theorem join3_mul [Fintype T] [Fintype W] [Fintype D]
    (A C : CMatrix (T × W)) (B E : CMatrix D) :
    join3 A B * join3 C E = join3 (A*C) (B*E) := by
  rw [join3,join3,submatrix_mul_equiv,← Matrix.mul_kronecker_mul,join3]

theorem join3_one [DecidableEq T] [DecidableEq W] [DecidableEq D] :
    join3 (1 : CMatrix (T × W)) (1 : CMatrix D) = 1 := by
  rw [join3,one_kronecker_one]
  ext ⟨i,u,d⟩ ⟨j,v,e⟩
  simp [Matrix.one_apply,and_assoc]

theorem join3_smul (a : ℝ) (A : CMatrix (T × W)) (B : CMatrix D) :
    join3 (a • A) B = a • join3 A B := by
  ext
  simp only [join3_entry,Matrix.smul_apply,smul_mul_assoc]

theorem join3_smul_right (a : ℝ) (A : CMatrix (T × W)) (B : CMatrix D) :
    join3 A (a • B) = a • join3 A B := by
  ext
  simp only [join3_entry,Matrix.smul_apply,mul_smul_comm]

theorem join3_sum {I : Type} [Fintype I] (A : I → CMatrix (T × W)) (B : CMatrix D) :
    ∑ i, join3 (A i) B = join3 (∑ i, A i) B := by
  ext
  simp only [join3_entry,Matrix.sum_apply,Finset.sum_mul]

theorem join3_mono [Fintype T] [Fintype W] [Fintype D]
    {A C : CMatrix (T × W)} {B : CMatrix D} (ha : A ≤ C) (hb : 0 ≤ B) :
    join3 A B ≤ join3 C B := by
  rw [Matrix.le_iff,join3,join3]
  exact (Matrix.le_iff.mp (kron_mono_left hb.posSemidef ha)).submatrix (Equiv.prodAssoc T W D).symm

theorem join3_mono_right [Fintype T] [Fintype W] [Fintype D]
    {A : CMatrix (T × W)} {B E : CMatrix D} (ha : 0 ≤ A) (hb : B ≤ E) :
    join3 A B ≤ join3 A E := by
  rw [Matrix.le_iff,join3,join3]
  exact (Matrix.le_iff.mp (kron_mono ha.posSemidef hb)).submatrix (Equiv.prodAssoc T W D).symm

theorem join3_cap (T D : Type) [Fintype T] [DecidableEq T] [DecidableEq D] (n h : ℕ) :
    (1 : CMatrix T) ⊗ₖ cap T D n h =
      join3 ((1 : CMatrix T) ⊗ₖ rowCut T n h) (1 : CMatrix (Words n D)) := by
  ext
  simp only [cap,join3_entry,Matrix.kroneckerMap_apply,mul_assoc]

variable [Fintype T] [DecidableEq T]

theorem port_entry (s : Fin n) (i j : T) (x y : Words n T) :
    Score.port (1 : CMatrix T) s (i,x) (j,y) = atSite s (Matrix.single i j (1:ℂ)) x y := by
  simp [Score.port,Matrix.sum_apply,Score.unit,Matrix.kroneckerMap_apply,
    Matrix.single_apply,ite_mul,ite_and]
  rfl

theorem port_sum (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    ∑ s : Fin n, Score.port (1 : CMatrix T) s = aligned T n := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply,port_entry,aligned,Matrix.of_apply,collectiveOp]

theorem port_nonneg [Nonempty T] (s : Fin n) : 0 ≤ Score.port (1 : CMatrix T) s := by
  rw [Score.port_one]
  exact smul_nonneg (by positivity : (0:ℂ) ≤ Fintype.card T)
    (Matrix.posSemidef_self_mul_conjTranspose _).nonneg

theorem aligned_le (T : Type) [Fintype T] [Nonempty T] [DecidableEq T] (n h : ℕ)
    (hh : 0 < h) :
    let P := (1 : CMatrix T) ⊗ₖ rowCut T n h
    P * aligned T n * P ≤ (Fintype.card T + (h : ℝ)) • (1 : CMatrix (T × Words n T)) := by
  intro P
  have hp : Pᴴ = P := by simp [P,conjTranspose_kronecker,rowCut_adjoint]
  have ha : 0 ≤ aligned T n := by
    rw [← port_sum]
    exact Finset.sum_nonneg fun s _ => port_nonneg s
  have he := ha.posSemidef.conjTranspose_mul_mul_same P
  rw [hp] at he
  rw [← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) he.nonneg]
  rw [aligned_eq,Matrix.mul_smul,Matrix.smul_mul,norm_smul,Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (row_bound T n h hh) (Nat.cast_nonneg _)) ?_
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

end QuantumSwitch.Accuracy.Optimal.Shared.ColumnSite
