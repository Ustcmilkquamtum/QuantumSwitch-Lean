import Accuracy.Cut.Axes
import Accuracy.Cut.Transfer

/-! # Testing the returned control in amplitude coordinates -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T X Y I J : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I]

def hit (L : MatrixMap X Y) (P : Matrix X I ℂ) (D : Matrix Y T ℂ) : ℝ :=
  ((D * Dᴴ) * L (P * Pᴴ)).trace.re

theorem on_target (A : Channel X Y) (P : Matrix X I ℂ) :
    partialTraceA (reference A.map P) = A.map (P * Pᴴ) := by
  obtain ⟨F,hF⟩ := MatrixMap.exists_kraus_of_choi_psd A.map A.completelyPositive
  rw [hF,reference_kraus]
  change MatrixMap.partialTraceA I Y (∑ b, pure (F b * P)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have ht (R : Matrix Y I ℂ) : MatrixMap.partialTraceA I Y (pure R) = R * Rᴴ := by
    ext
    simp [MatrixMap.partialTraceA,partialTraceA,pure,Matrix.mul_apply]
  rw [ht,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem hit_close {A B : Channel X Y} {ε : ℝ} (hc : CompleteBound A B ε)
    (P : Matrix X I ℂ) (D : Matrix Y T ℂ) (hp : mass P = 1) (hd : Dᴴ * D = 1) :
    |hit A.map P D - hit B.map P D| ≤ ε := by
  have he : Good (D*Dᴴ) := by
    apply good_projection
    · simp [Matrix.conjTranspose_mul]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hd, Matrix.one_mul]
  apply effect_error he
  · rw [A.tracePreserving, B.tracePreserving]
  · refine le_trans ?_ ((traceNorm_partialTraceA_le_matrix _).trans (reference_close hc P hp))
    have hh : partialTraceA (reference A.map P - reference B.map P) =
        A.map (P*Pᴴ) - B.map (P*Pᴴ) := by
      rw [← on_target, ← on_target B]
      exact map_sub (MatrixMap.partialTraceA I Y) _ _
    rw [hh]

omit [DecidableEq I] [DecidableEq T] in
theorem hit_kraus [Fintype J] (M : J → Matrix Y X ℂ) (P : Matrix X I ℂ) (D : Matrix Y T ℂ) :
    hit (MatrixMap.ofKraus M) P D = ∑ j, mass (Dᴴ * M j * P) := by
  simp only [hit, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mass, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc D, Matrix.trace_mul_comm D]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem hit_le (A : Channel X Y) (P : Matrix X I ℂ) (D : Matrix Y T ℂ)
    (hd : Dᴴ * D = 1) : hit A.map P D ≤ mass P := by
  have h := good_projection (E := D*Dᴴ) (by simp [Matrix.conjTranspose_mul])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hd, Matrix.one_mul])
  have ht := pair_mono h.2 (A.mapsPositive _ (posSemidef_self_mul_conjTranspose P)).nonneg
  rw [Matrix.one_mul, A.tracePreserving] at ht
  exact ht

theorem real_hit {A B : Channel X Y} {ε : ℝ} (hc : CompleteBound A B ε)
    (P : Matrix X I ℂ) (D : Matrix Y T ℂ) (hp : mass P = 1) (hd : Dᴴ * D = 1)
    [Fintype J] {M : J → Matrix Y X ℂ} (h : B.map = MatrixMap.ofKraus M)
    (hz : ∀ j, Dᴴ * M j * P = 0) : hit A.map P D ≤ ε := by
  have hh := (abs_le.mp (hit_close hc P D hp hd)).2
  rw [h,hit_kraus] at hh
  simpa [hz,mass] using hh

variable {E : Axes X T} {D : Axes Y T} {A B : Channel X Y} {ε : ℝ}

theorem hit_wrong (hc : CompleteBound A B ε) (h : Aligned E D B)
    (P : Matrix T I ℂ) (hp : mass P = 1) :
    hit A.map (E.F * P) D.G ≤ ε ∧ hit A.map (E.G * P) D.F ≤ ε ∧
      hit A.map (E.plus * P) D.minus ≤ ε := by
  obtain ⟨J,inst,M,hm,hM⟩ := h
  refine ⟨real_hit hc _ _ (by rw [mass_isometry E.left, hp]) D.right hm ?_,
    real_hit hc _ _ (by rw [mass_isometry E.right, hp]) D.left hm ?_,
    real_hit hc _ _ (by rw [mass_isometry E.plus_iso, hp]) D.minus_iso hm ?_⟩
  · intro j
    obtain ⟨W,hf,hg⟩ := hM j
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M j), hf, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, D.reverse, Matrix.zero_mul, Matrix.zero_mul]
  · intro j
    obtain ⟨W,hf,hg⟩ := hM j
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M j), hg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, D.cross, Matrix.zero_mul, Matrix.zero_mul]
  · intro j
    obtain ⟨W,hf,hg⟩ := hM j
    have hplus : M j * E.plus = D.plus * W := by
      rw [Axes.plus, Axes.plus, Matrix.mul_smul, Matrix.mul_add,hf,hg,
        Matrix.smul_mul, Matrix.add_mul]
    have horth : D.minusᴴ * D.plus = 0 := by
      rw [Axes.minus,Axes.plus,Matrix.conjTranspose_smul, Matrix.smul_mul,Matrix.mul_smul,
        Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
        D.left,D.cross,D.reverse,D.right,add_zero,zero_add,sub_self,smul_zero,smul_zero]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M j), hplus, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, horth, Matrix.zero_mul, Matrix.zero_mul]

end QuantumSwitch.Accuracy.Cut
