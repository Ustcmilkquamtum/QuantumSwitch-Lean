import Accuracy.Cut.Hit
import Accuracy.Cut.Sheet

/-!
# Returned control amplitudes, grouped by private erasure history

The grouping in this file is arbitrary. The same Kraus purification is
used for both input controls and for their coherent superposition.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T X Y I J : Type} {Z W : J → Type}
  [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

abbrev Returns (X Y : Type) (Z W : J → Type) := (Σ j, Z j × W j) → Matrix Y X ℂ

def read (F : Returns X Y Z W) (P : Matrix X I ℂ) (D : Matrix Y T ℂ) :
    ArrayM (fun j => I × Z j) (fun j => W j × T) :=
  fun j => Matrix.of fun iz at' => (Dᴴ * F ⟨j,iz.2,at'.1⟩ * P) at'.2 iz.1

variable [Fintype J] [∀ j, Fintype (Z j)] [∀ j, Fintype (W j)]

omit [DecidableEq I] [DecidableEq T] in
theorem read_energy (F : Returns X Y Z W) (P : Matrix X I ℂ) (D : Matrix Y T ℂ) :
    energy (read F P D) = hit (MatrixMap.ofKraus F) P D := by
  rw [hit_kraus,energy,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mass_abs, Fintype.sum_prod_type, read, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype T] [DecidableEq T] [DecidableEq X] [DecidableEq Y] [Fintype I]
  [DecidableEq I] [Fintype J] [∀ j, Fintype (Z j)] [∀ j, Fintype (W j)] in
theorem read_plus (F : Returns X Y Z W) (P Q : Matrix X I ℂ) (D E : Matrix Y T ℂ) :
    read F (half • (P+Q)) (half • (D-E)) =
      (2:ℂ)⁻¹ • ((read F P D - read F Q E) - (read F P E - read F Q D)) := by
  funext j
  ext a b
  simp only [read, Matrix.of_apply, Matrix.conjTranspose_smul, half_star,
    Matrix.conjTranspose_sub,Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_add, Pi.smul_apply,Pi.sub_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply,smul_eq_mul]
  rw [← half_square]
  ring

omit [DecidableEq I] [DecidableEq T] in
theorem energy_half (F : ArrayM (fun j => I × Z j) (fun j => W j × T)) :
    energy ((2:ℂ)⁻¹ • F) = (1/4 : ℝ) * energy F := by
  rw [energy,energy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, mass_abs,Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_mul,mul_pow,norm_inv]
  norm_num

variable [∀ j, DecidableEq (Z j)]

theorem read_transfer {E : Axes X T} {D : Axes Y T} {A B : Channel X Y} {ε : ℝ}
    (hc : CompleteBound A B ε) (h : Aligned E D B) (he : 0 ≤ ε)
    (P : Matrix T I ℂ) (hp : mass P = 1) (F : Returns X Y Z W)
    (hf : A.map = MatrixMap.ofKraus F) :
    let x := read F (E.F*P) D.F
    let y := read F (E.G*P) D.G
    let u := read F (E.F*P) D.G
    let v := read F (E.G*P) D.F
    ∑ j, traceNorm ((x j * (x j)ᴴ + u j * (u j)ᴴ) - (y j * (y j)ᴴ + v j * (v j)ᴴ))
      ≤ 8 * Real.sqrt ε + 2 * ε := by
  obtain ⟨hu,hv,hm⟩ := hit_wrong hc h P hp
  apply control_transfer he
  · rw [read_energy, ← hf]
    exact (hit_le A _ _ D.left).trans (by rw [mass_isometry E.left, hp])
  · rw [read_energy, ← hf]
    exact (hit_le A _ _ D.right).trans (by rw [mass_isometry E.right,hp])
  · rwa [read_energy, ← hf]
  · rwa [read_energy, ← hf]
  · rw [hf, ← read_energy, Axes.plus, Axes.minus, Matrix.smul_mul, Matrix.add_mul,
      read_plus, energy_half] at hm
    linarith

end QuantumSwitch.Accuracy.Cut
