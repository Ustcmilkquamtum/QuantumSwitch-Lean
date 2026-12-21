import Accuracy.Optimal.Moments.GramIBP

/-! # Matrix-valued Gram polynomials and their finite Gaussian means -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {T I J U : Type} [Fintype T] [DecidableEq T] {f g : CMatrix T → ℂ}

def MeanK (F : CMatrix T → Matrix I J ℂ) := meanMat (standard (T × T)) (F ∘ collectiveK)

def PolyK (F : CMatrix T → Matrix I J ℂ) : Prop := ∀ i j, Algebraic (fun K => F K i j)

variable {F G : CMatrix T → Matrix I J ℂ}

namespace PolyK

omit [Fintype T] [DecidableEq T]

theorem const (B : Matrix I J ℂ) : PolyK (T := T) (fun _ => B) :=
  fun _ _ => Algebraic.const _

theorem add (h : PolyK F) (g : PolyK G) : PolyK (fun K => F K + G K) :=
  fun i j => (h i j).add (g i j)

theorem smul (h : PolyK F) (hf : Algebraic f) : PolyK (fun K => f K • F K) :=
  fun i j => hf.mul (h i j)

theorem sum {R : Type} [Fintype R] {A : R → CMatrix T → Matrix I J ℂ}
    (h : ∀ r, PolyK (A r)) : PolyK (fun K => ∑ r, A r K) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact Algebraic.sum _ fun r => h r i j

theorem mul [Fintype J] {A : CMatrix T → Matrix J U ℂ} (h : PolyK F) (g : PolyK A) :
    PolyK (fun K => F K * A K) :=
  fun i j => Algebraic.sum _ fun r => (h i r).mul (g r j)

theorem pow [Fintype I] [DecidableEq I] {A : CMatrix T → CMatrix I} (h : PolyK A) (n : ℕ) :
    PolyK (fun K => A K ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem kron {U V : Type} {A : CMatrix T → Matrix U V ℂ} (h : PolyK F) (g : PolyK A) :
    PolyK (fun K => F K ⊗ₖ A K) := fun i j => (h i.1 j.1).mul (g i.2 j.2)

end PolyK

omit [DecidableEq T] in
theorem PolyK.int (h : PolyK F) : intMat (standard (T × T)) (F ∘ collectiveK) := by
  classical
  exact fun i j => (h i j).gram_int

omit [DecidableEq T] in
theorem meanK_left [Fintype I] (h : PolyK F) (B : Matrix U I ℂ) :
    MeanK (fun K => B * F K) = B * MeanK F := meanMat_left h.int _

omit [DecidableEq T] in
theorem meanK_right [Fintype J] (h : PolyK F) (B : Matrix J U ℂ) :
    MeanK (fun K => F K * B) = MeanK F * B := meanMat_right h.int _

omit [DecidableEq T] in
theorem meanK_add (h : PolyK F) (g : PolyK G) :
    MeanK (fun K => F K + G K) = MeanK F + MeanK G := by
  ext i j
  exact integral_add (h.int i j) (g.int i j)

omit [DecidableEq T] in
theorem meanK_smul (z : ℂ) (F : CMatrix T → Matrix I J ℂ) :
    MeanK (fun K => z • F K) = z • MeanK F := by
  ext i j
  exact integral_const_mul z _

omit [DecidableEq T] in
theorem meanK_sum {R : Type} [Fintype R] {A : R → CMatrix T → Matrix I J ℂ}
    (h : ∀ r, PolyK (A r)) : MeanK (fun K => ∑ r, A r K) = ∑ r, MeanK (A r) := by
  ext i j
  simp only [MeanK,meanMat_apply,Function.comp_apply,Matrix.sum_apply]
  exact integral_finsetSum _ fun r _ => (h r).int i j

theorem meanK_ibp {i j : T} (hf : PolyK F)
    (hd : ∀ K, Tangent (fun z => F (flowAt i j K z)) (G K)) :
    MeanK (fun K => K j i • F K) =
      ((Fintype.card T:ℂ) * delta j i) • MeanK F + MeanK G := by
  ext r t
  exact (hf r t).ibp (i := i) (j := j) (g := fun K => G K r t) fun K => hd K r t

end QuantumSwitch.Accuracy.Optimal.Moments
