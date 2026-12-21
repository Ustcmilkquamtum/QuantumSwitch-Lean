import Accuracy.Optimal.Moderate.Tape
import Accuracy.Optimal.Moderate.PrivateFilter

/-!
# An exact implementation of distinct insertions

Each success is put in an equal superposition of two flags. A mark
takes the unused flag to the used flag. Thus a second local mark is
identically zero, while a single mark recovers the original matrix
unit after normalization.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {C : Protocol k n} {t s : Fin n}
  {X Y : Finset (Fin n)} {A B : Location k n}

abbrev Colour := Bit × Flag

abbrev Ink (k : ℕ) := Colour × Pair k

def live (j d : Bit) : Colour := (j,true,.inl d)

def letterSite (j : Bit) (e : Record k) : Ink k := (live j e.1,e.2)

def labelled (D : Geometry k) : Matrix (Ink k) (Private k) ℂ :=
  Matrix.of fun z e => bell 2 * filterBranch D z.1.2 z.2 e

def exposeRaw (D : Geometry k) := labelled D * D.liftMatrix

def overwriteMark (e : Stamp k) : CMatrix (Ink k) :=
  Matrix.single (letterSite 1 e.1) (letterSite 0 e.2) 8

theorem labelled_iso (D : Geometry k) : (labelled D)ᴴ * labelled D = 1 := by
  ext i j
  have he (f : Flag) (r : Bit) :
      ∑ x : Pair k, conj (labelled D ((r,f),x) i) * labelled D ((r,f),x) j =
      ((2:ℂ)⁻¹) * ((filterBranch D f)ᴴ * filterBranch D f) i j := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [labelled,Matrix.of_apply,map_mul,conj_bell,Matrix.conjTranspose_apply,
      show ∀ z : ℂ, star z = conj z from fun _ => rfl]
    rw [← show bell 2 * bell 2 = (2:ℂ)⁻¹ by simpa using bell_sq 2]
    ring
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,show ∀ z : ℂ, star z = conj z from fun _ => rfl]
  rw [Fintype.sum_prod_type]
  simp only [he,← Finset.mul_sum]
  rw [← Matrix.sum_apply,filter_branch_complete]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem exposeRaw_pair (D : Geometry k) : (exposeRaw D)ᴴ * exposeRaw D = metric D.Z := by
  rw [exposeRaw,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (labelled D)ᴴ,labelled_iso,Matrix.one_mul,D.gram_metric]

theorem exposeRaw_entry (D : Geometry k) (e : Record k) (i : Bit) (z : Private k) :
    exposeRaw D (letterSite i e) z =
      if z = .inl e then bell 2 * (2:ℂ)⁻¹ else 0 := by
  change ∑ y, (bell 2 * filterBranch D (true,.inl e.1) e.2 y) * D.liftMatrix y z = _
  rw [filter_active]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,
    D.decode_lift,selectColour,Matrix.of_apply]
  split <;> simp_all

theorem overwrite_cancel (a b : Stamp k) : overwriteMark a * overwriteMark b = 0 := by
  simp [overwriteMark,Matrix.single_mul_single_of_ne,letterSite,live]

theorem overwrite_pull (D : Geometry k) (a : Stamp k) :
    (exposeRaw D)ᴴ * (overwriteMark a * exposeRaw D) = matrixUnit a := by
  ext i j
  simp [overwriteMark,Matrix.mul_apply,Matrix.single_apply,ite_mul,mul_ite,ite_and,
    exposeRaw_entry,matrixUnit,eq_comm]
  all_goals
    split_ifs <;> simp_all
    have hb : bell 2 * bell 2 = (2:ℂ)⁻¹ := by simpa using bell_sq 2
    rw [map_ofNat]
    linear_combination -2 * hb


end QuantumSwitch.Accuracy.Optimal.Moderate
