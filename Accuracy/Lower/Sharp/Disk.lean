import Accuracy.Lower.Dephase
import Accuracy.Lower.Sharp.Wirtinger

/-!
# Dephasing on the full unit disk

Every realization of the two by two Gram matrix gives the same channel.
The triangular realization proves positivity on the closed disk, including
its singular boundary.
-/

open Matrix QIT QuantumSwitch.Circuit
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

def gram (z : ℂ) : Op := !![1, z; conj z, 1]
def disk (z : ℂ) : LocalMap := dephase + (z • up + conj z • down)
def records (R : Op) : LocalFamily := fun r => diagonal (fun i => R r i)

theorem gram_exists {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ R : Op, Rᴴ * R = gram z := by
  let t : ℝ := Real.sqrt (1 - ‖z‖^2)
  have ht : (t:ℂ)^2 = 1 - (‖z‖:ℂ)^2 := by
    rw [← Complex.ofReal_pow, show t^2 = _ from Real.sq_sqrt
      (show 0 ≤ 1 - ‖z‖^2 by nlinarith [norm_nonneg z])]
    push_cast
    rfl
  refine ⟨!![1, z; 0, (t:ℂ)], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_mul']
  rw [abs_of_nonneg (show 0 ≤ t from Real.sqrt_nonneg _), ht]
  ring

theorem records_tp {R : Op} {z : ℂ} (h : Rᴴ * R = gram z) :
    ∑ r, (records R r)ᴴ * records R r = 1 := by
  ext i j
  have he := congrArg (fun A : Op => A i i) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at he
  have hd : gram z i i = 1 := by fin_cases i <;> rfl
  rw [hd] at he
  by_cases hij : i = j
  · subst j
    simpa [records, Matrix.sum_apply, Matrix.diagonal_conjTranspose, diagonal_mul_diagonal] using he
  · simp [records, Matrix.sum_apply, Matrix.diagonal_conjTranspose, diagonal_mul_diagonal, hij]

theorem records_map {R : Op} {z : ℂ} (h : Rᴴ * R = gram z) :
    MatrixMap.ofKraus (records R) = disk z := by
  apply LinearMap.ext
  intro X
  ext i j
  have he := congrArg (fun A : Op => A j i) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at he
  calc
    _ = gram z j i * X i j := by
      rw [← he, Finset.sum_mul]
      simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        records, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Pi.star_apply]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      fin_cases i <;> fin_cases j <;>
        simp [gram, disk, dephase_apply, up_apply, down_apply]

theorem disk_physical {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ X : Channel Bit Bit, X.map = disk z := by
  obtain ⟨R,h⟩ := gram_exists hz
  exact ⟨{
    map := MatrixMap.ofKraus (records R)
    completelyPositive := MatrixMap.ofKraus_completelyPositive _
    mapsPositive := MatrixMap.ofKraus_mapsPositive _
    tracePreserving := MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
      (by simpa [MatrixMap.krausAdjoint] using records_tp h)
  }, records_map h⟩

theorem disk_coherence (z : ℂ) :
    disk z (Matrix.single 1 0 1) = z • Matrix.single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [disk, dephase_apply, up_apply, down_apply]

theorem ideal {X Y : Channel Bit Bit} {z w : ℂ}
    (hx : X.map = disk z) (hy : Y.map = disk w) :
    (qSwitch X Y).map (Matrix.single (0,1) (0,0) 1) (0,1) (0,0) = z * w := by
  let ρ : CMatrix CT := Matrix.single (0,1) (0,0) 1
  have hρ : controlBlock ρ 0 0 = Matrix.single 1 0 1 := by
    ext i j; simp [ρ, controlBlock, single_apply]
  change controlBlock ((qSwitch X Y).map ρ) 0 0 1 0 = _
  rw [qSwitch_block_zero, hx, hy, hρ, disk_coherence, map_smul, disk_coherence]
  simp

end QuantumSwitch.Accuracy.Lower.Sharp
