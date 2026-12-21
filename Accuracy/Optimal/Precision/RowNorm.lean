import Accuracy.Optimal.Precision.LocalBound

/-!
# Operator rows indexed by a finite set

The bound is on a map out of a direct sum. Changes to the spectator
registers and changes of isometric realization preserve the same bound.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {I J X Y Z T : Type}
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

def rowOf (A : I → Matrix Y X ℂ) : Matrix Y (I × X) ℂ :=
  Matrix.of fun y p => A p.1 y p.2

def RowNorm (a : ℝ) (A : I → Matrix Y X ℂ) : Prop := Bound a (rowOf A)

omit [Fintype I] [Fintype X] in
theorem rowGram (A : I → Matrix Y X ℂ) (i j : I) (x y : X) :
    ((rowOf A)ᴴ * rowOf A) (i,x) (j,y) = ((A i)ᴴ * A j) x y := rfl

namespace RowNorm

variable {a b : ℝ} {A : I → Matrix Y X ℂ}

theorem mono (h : RowNorm a A) (hab : a ≤ b) : RowNorm b A :=
  Bound.mono h hab

theorem of_gram {B : I → Matrix Z X ℂ} (h : RowNorm a A)
    (hg : ∀ i j, (B i)ᴴ * B j = (A i)ᴴ * A j) : RowNorm a B := by
  have h1 : (rowOf B)ᴴ * rowOf B = (rowOf A)ᴴ * rowOf A := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [rowGram,rowGram,hg]
  intro v
  have he : weight (rowOf B *ᵥ v) = weight (rowOf A *ᵥ v) := by
    apply Complex.ofReal_injective
    rw [← overlap_self,← overlap_self,adjoint_pair,adjoint_pair (rowOf A),
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h1]
  rw [he]
  exact h v

theorem sum_bound (h : RowNorm a A) (v : I → X → ℂ) :
    weight (∑ i, A i *ᵥ v i) ≤ a * ∑ i, weight (v i) := by
  have he : rowOf A *ᵥ uncurry v = ∑ i, A i *ᵥ v i := by
    funext y
    simp only [rowOf,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,uncurry_apply_pair,
      Matrix.of_apply,Finset.sum_apply]
  have hb := h (uncurry v)
  rw [he,weight_prod] at hb
  exact hb

theorem of_sum (h : ∀ v : I → X → ℂ,
    weight (∑ i, A i *ᵥ v i) ≤ a * ∑ i, weight (v i)) : RowNorm a A := by
  intro v
  have he : rowOf A *ᵥ v = ∑ i, A i *ᵥ curry v i := by
    funext y
    simp only [rowOf,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,curry_apply,
      Matrix.of_apply,Finset.sum_apply]
  rw [he,weight_prod v]
  exact h (curry v)

theorem each [DecidableEq I] (h : RowNorm a A) (i : I) : Bound a (A i) := by
  intro v
  have h1 := h.sum_bound (fun j => if i = j then v else 0)
  simp only [apply_ite (Matrix.mulVec _),apply_ite weight,Matrix.mulVec_zero,weight_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h1
  exact h1

theorem right [DecidableEq Z] (h : RowNorm a A) :
    RowNorm a (fun i => A i ⊗ₖ (1 : CMatrix Z)) :=
  ((Bound.tensor_right (Z := Z) h).permute (Equiv.prodAssoc I X Z).symm (Equiv.refl _))

theorem left [DecidableEq Z] (h : RowNorm a A) :
    RowNorm a (fun i => (1 : CMatrix Z) ⊗ₖ A i) :=
  ((Bound.tensor_left (Z := Z) h).permute (⟨fun p : I × Z × X => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩ : I × Z × X ≃ Z × I × X) (Equiv.refl _))

theorem post {M : Matrix Z Y ℂ} (h : RowNorm a A)
    (hm : Bound b M) (hb : 0 ≤ b) : RowNorm (b*a) (fun i => M * A i) :=
  Bound.comp h hm hb

theorem pre {M : Matrix X Z ℂ} (h : RowNorm a A) (ha : 0 ≤ a)
    (hm : Bound b M) : RowNorm (a*b) (fun i => A i * M) := by
  apply of_sum
  intro v
  simp only [← Matrix.mulVec_mulVec]
  rw [mul_assoc]
  exact (h.sum_bound _).trans (mul_le_mul_of_nonneg_left
    (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hm (v i)) ha)

theorem place [DecidableEq X] [DecidableEq Y]
    {P : Matrix Z Y ℂ} {Q : Matrix T X ℂ}
    (h : RowNorm a A) (ha : 0 ≤ a) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) :
    RowNorm a (fun i => P * A i * Qᴴ) := by
  simpa only [mul_one,one_mul] using!
    (h.post (iso_bound hp) (by norm_num)).pre (by simpa using ha) ((iso_bound hq).adjoint (by simp))

theorem coeff [DecidableEq X] {W : Matrix I J ℂ} (h : RowNorm a A) (ha : 0 ≤ a)
    (hw : Bound b W) : RowNorm (a*b) (fun j => ∑ i, W i j • A i) := by
  have he : rowOf (fun j => ∑ i, W i j • A i) =
      rowOf A * (W ⊗ₖ (1 : CMatrix X)) := by
    ext y ⟨j,x⟩
    simp only [rowOf,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold RowNorm
  rw [he]
  exact hw.tensor_right.comp h ha

theorem total (f : J → I → Matrix Y X ℂ) (h : ∀ j, RowNorm a (f j)) :
    RowNorm ((Fintype.card J : ℝ)^2 * a) (fun i => ∑ j, f j i) := by
  apply of_sum
  intro v
  simp only [Matrix.sum_mulVec]
  rw [Finset.sum_comm]
  refine (weight_sum_le _ _).trans ?_
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).sum_bound v
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  exact le_of_eq (by ring)

end RowNorm

end QuantumSwitch.Accuracy.Optimal.Precision
