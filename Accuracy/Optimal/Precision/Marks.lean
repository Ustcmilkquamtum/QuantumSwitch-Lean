import Accuracy.Optimal.Precision.WaveResidual

/-!
# Ordered releases and the normalization of the three mark arrays

The time convention is a pair of successive calls indexed by each
round. The A mark in a pair precedes the B mark in that same pair.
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

open MarkArray Capture

variable {q : ℕ} {X : Type}

structure Marks (k q : ℕ) (X : Type) where
  left : Fin q → Pair k → Pair k → CMatrix X
  right : Fin q → Pair k → Pair k → CMatrix X

namespace Marks

variable (D : Marks k q X)

def flip : Marks k q X where
  left s l m := (D.left s l.swap m.swap)ᴴ
  right t l m := (D.right t l.swap m.swap)ᴴ

theorem flip_flip : D.flip.flip = D := by simp [flip]

variable [Fintype X]

def Independent : Prop :=
  ∀ s t l m g, D.left s l g * D.right t l m = D.right t l m * D.left s l g

def one (s : Fin q) (l : Pair k) : CMatrix (Hidden k X) :=
  (k:ℂ)⁻¹ • ∑ m, D.left s l m ⊗ₖ columnUnit m

def two (t : Fin q) (l : Pair k) : CMatrix (Hidden k X) :=
  (k:ℂ)⁻¹ • ∑ m, D.right t l m ⊗ₖ columnUnit m

def single : MarkArray k (Hidden k X) :=
  fun l => (k:ℂ)⁻¹ • ∑ s, D.one s l

def ordered : MarkArray k (Hidden k X) :=
  fun m => ((k:ℂ)⁻¹)^3 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, ∑ g,
    (D.left s l g * D.right t l m) ⊗ₖ columnUnit g

def reverse : MarkArray k (Hidden k X) :=
  fun m => ((k:ℂ)⁻¹)^3 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, ∑ g,
    (D.left s l m * D.right t l g) ⊗ₖ columnUnit g

omit [Fintype X] in
theorem single_dual : dual D.single = D.flip.single := by
  funext l
  simp only [dual,single,one,flip,Matrix.conjTranspose_smul,Complex.star_def,
    map_inv₀,map_natCast,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,Lens.col_adjoint]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem left_right (h : D.Independent) (s t : Fin q) (i g l : Pair k) :
    (D.left s i g * D.right t i l)ᴴ = (D.left s i g)ᴴ * (D.right t i l)ᴴ := by
  rw [h s t i l g,Matrix.conjTranspose_mul]

theorem ordered_dual (h : D.Independent) : dual D.ordered = D.flip.ordered := by
  funext l
  simp only [dual,ordered,flip,Matrix.conjTranspose_smul,Complex.star_def,
    map_inv₀,map_natCast,map_pow,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,
    Lens.col_adjoint,left_right D h]
  refine congrArg (((k:ℂ)⁻¹)^3 • ·) ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun j => ?_
  rfl

theorem reverse_dual (h : D.Independent) : dual D.reverse = D.flip.reverse := by
  funext l
  simp only [dual,reverse,flip,Matrix.conjTranspose_smul,Complex.star_def,
    map_inv₀,map_natCast,map_pow,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker,
    Lens.col_adjoint,left_right D h]
  refine congrArg (((k:ℂ)⁻¹)^3 • ·) ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun j => ?_
  rfl

end Marks

end QuantumSwitch.Accuracy.Optimal.Precision
