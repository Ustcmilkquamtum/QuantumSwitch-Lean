import Accuracy.Allocation.Test.BellRead
import Accuracy.TwoSidedCorrection.JointError

/-! # Linear cross response and its complete-norm control -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def corner (C : Layout I T) (F : MatrixMap T.controlled T.controlled) : CMatrix (Pair I) :=
  (2:ℂ) • (read (indexTag C 1) * Cut.reference F (tags C) * (read (indexTag C 0))ᴴ)

theorem ref_linear {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (F G : MatrixMap X X) (P : Matrix X Y ℂ) (z : ℂ) :
    Cut.reference (F + z • G) P = Cut.reference F P + z • Cut.reference G P := by
  ext
  simp only [Cut.reference,Circuit.kron_add_smul_left,LinearMap.add_apply,LinearMap.smul_apply,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply]

theorem corner_linear (C : Layout I T) (F G : MatrixMap T.controlled T.controlled) (z : ℂ) :
    corner C (F + z • G) = corner C F + z • corner C G := by
  simp only [corner,ref_linear,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_comm (2:ℂ) z]

def responseMap (C : Layout I T) :
    MatrixMap T.controlled T.controlled →ₗ[ℂ] CMatrix (Pair I) where
  toFun := corner C
  map_add' F G := by simpa using corner_linear C F G 1
  map_smul' z G := by
    have hz : corner C 0 = 0 := by
      have h : corner C 0 = corner C 0 + corner C 0 := by simpa using corner_linear C 0 0 1
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    simpa [hz] using corner_linear C 0 G z

theorem responseMap_close [Nonempty I] (C : Layout I T) (G J : Channel T.controlled T.controlled)
    (h : CompleteBound G J ε) :
    traceNorm (responseMap C (G.map - J.map)) ≤ 4*ε := by
  rw [map_sub]
  change traceNorm (corner C G.map - corner C J.map) ≤ _
  rw [corner,corner,← smul_sub,← Matrix.sub_mul,← Matrix.mul_sub,trace_smul_norm,
    Complex.norm_ofNat]
  have hv := Cut.reference_close h (tags C) (tags_mass C)
  have h₀ := read_norm (tag_inj C 0)
  have h₁ := read_norm (tag_inj C 1)
  have h₂ := (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₀
  have hx := (TwoSided.traceNorm_sandwich_le (read (indexTag C 1))
    (read (indexTag C 0)) (Cut.reference G.map (tags C) - Cut.reference J.map (tags C))).trans
    ((mul_le_of_le_one_left (traceNorm_nonneg _) h₂).trans hv)
  linarith

def cross (C : Layout I T) (V : CMatrix T.controlled) :=
  wave C 1 V * (wave C 0 V)ᴴ

theorem corner_pure (C : Layout I T) (V : CMatrix T.controlled) :
    (2:ℂ) • (read (indexTag C 1) * Cut.pure (V * tags C) * (read (indexTag C 0))ᴴ) =
      cross C V := by
  have he : Cut.pure (V * tags C) = col (V * tags C) * (col (V * tags C))ᴴ := by
    ext
    simp [Cut.pure,col,Matrix.mul_apply]
  have hr (d : Color) : read (indexTag C d) * col (V * tags C) = bitScale • wave C d V := by
    ext y ⟨⟩
    rw [read_eval]
    exact tags_entry C d V y
  rw [he,← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.conjTranspose_mul,hr,hr,
    Matrix.conjTranspose_smul,show star bitScale = bitScale from bell_real,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul bitScale bitScale,half,smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_smul]
  rfl

theorem responseMap_kraus {J : Type} [Fintype J] (C : Layout I T) (K : J → CMatrix T.controlled) :
    responseMap C (MatrixMap.ofKraus K) = ∑ j, cross C (K j) := by
  change corner C (MatrixMap.ofKraus K) = _
  simp only [corner,Cut.reference_kraus,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  exact sum_congr rfl fun j _ => corner_pure C (K j)

end QuantumSwitch.Accuracy.Allocation.Test
