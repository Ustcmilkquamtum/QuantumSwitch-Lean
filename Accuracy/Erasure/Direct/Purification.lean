import Accuracy.Erasure.Direct.Timing
import Accuracy.Cut.Return

/-!
# Purifications grouped by early private records

Both timing assignments use the same joint Kraus family. A permutation
of output coordinates can be conditioned on the external control.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score

variable {I X Y J : Type} {Z W C : J → Type}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [∀ j, Fintype (Z j)] [∀ j, Fintype (W j)]

def arrange (F : Returns I Y Z W) : ArrayM (fun j => I × Z j) (fun j => W j × Y) :=
  fun j => Matrix.of fun iz wy => F ⟨j,iz.2,wy.1⟩ wy.2 iz.1

theorem arrange_mass (F : Returns I Y Z W) :
    energy (arrange F) = ∑ a, mass (F a) := by
  rw [energy, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mass_abs, Fintype.sum_prod_type, arrange, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def arm (K : Returns X Y Z W) (P : Matrix X I ℂ) (e : Y ≃ Y) :
    ArrayM (fun j => I × Z j) (fun j => W j × Y) :=
  arrange fun a => (K a * P).submatrix e id

theorem arm_mass [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    (K : Returns X Y Z W) (P : Matrix X I ℂ) (e : Y ≃ Y)
    (Γ : Channel X Y) (h : Γ.map = MatrixMap.ofKraus K) :
    energy (arm K P e) = mass P := by
  rw [arm, arrange_mass]
  have he := congrArg Complex.re (reference_tp Γ P)
  rw [h, reference_kraus, Matrix.trace_sum, Complex.re_sum] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Cut.pure_trace, mass]
  exact congrArg Complex.re (by
    rw [Matrix.trace_mul_comm, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.trace_mul_comm])

theorem arm_probability [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    (K : Returns X Y Z W) (P Q : Matrix X I ℂ) (e : Y ≃ Y) :
    (negative I e * reference (MatrixMap.ofKraus K) (tag P Q)).trace.re =
      energy (arm K P (Equiv.refl Y) - arm K Q e) / 4 := by
  have ha : arm K P (Equiv.refl Y) - arm K Q e =
      arrange (fun a => K a * P - (K a * Q).submatrix e id) := rfl
  rw [ha, arrange_mass, reference_kraus, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [timing_probability, Cut.pure_trace, Complex.mul_re, mass]
  norm_num
  ring

omit [Fintype I] [Fintype J] [∀ j, Fintype (Z j)] in
theorem arm_hidden [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
    (K : ∀ j, W j → Matrix Y (C j) ℂ) (G : ∀ j, Z j → Matrix (C j) X ℂ)
    (hk : ∀ j, ∑ w, (K j w)ᴴ * K j w = 1)
    (P : Matrix X I ℂ) (e : Y ≃ Y) (j : J) :
    let A := arm (assemble K G) P e j
    A * Aᴴ = hidden_general (fun z => G j z * P) := by
  ext ⟨i,z⟩ ⟨i',z'⟩
  have h (M N : Matrix (C j) X ℂ) : ∑ w, (K j w * M * P)ᴴ * (K j w * N * P) =
      (M * P)ᴴ * (N * P) := by
    have hs (w : W j) : (K j w * M * P)ᴴ * (K j w * N * P) =
        (M * P)ᴴ * ((K j w)ᴴ * K j w) * (N * P) := by
      simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    simp_rw [hs]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hk, Matrix.mul_one]
  change _ = ((G j z' * P)ᴴ * (G j z * P)) i' i
  rw [← h, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end QuantumSwitch.Accuracy.Erasure.Direct
