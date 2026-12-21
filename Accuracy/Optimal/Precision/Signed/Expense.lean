import Accuracy.Optimal.Precision.Signed.Watch

/-! # The net correction on one selected tag -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

def extend (H : CMatrix (Record k)) : CMatrix (Raw k) :=
  Matrix.fromBlocks H 0 0 0

def test (u v : Axes k) (γ : ℝ) := (1 : CMatrix (Release k)) + γ • expose (pairTest u v)

theorem test_none (u v : Axes k) (γ : ℝ) : test u v γ none none = 1 := by
  simp [test,expose_none]

theorem test_some (u v : Axes k) (γ : ℝ) :
    (test u v γ).submatrix some some = 1 + γ • pairTest u v := by
  ext; simp [test,expose,Matrix.one_apply]

variable (u v : Axes k) (A B : CMatrix (Record k)) {M : Type} (V : CMatrix M)

theorem skipped (γ : ℝ) : testEffect A false (test u v γ) V = mass A V := by
  rw [testEffect,shutter_hidden,test_none,one_smul,Iso.back_identity,mass]

def returned (b : Bit) (η : ℝ) :=
  Iso.back (keepRaw B) (1 - η • coordinate u v b) ⊗ₖ V

theorem selected (γ η : ℝ) :
    testEffect A true (test u v γ) V +
      (returned u v B V 0 η + returned u v B V 1 η) =
      mass A V + (mass B V + mass B V) +
       extend (γ • Iso.back A (pairTest u v) - η • Iso.back B (rawTest u v)) ⊗ₖ V := by
  have he :
      extend (γ • Iso.back A (pairTest u v) - η • Iso.back B (rawTest u v)) =
        γ • Iso.back (keepRaw A) (pairTest u v) - η • Iso.back (keepRaw B) (rawTest u v) := by
    rw [keepRaw_back,keepRaw_back,extend]
    ext (i|i) (j|j) <;> simp
  rw [he,testEffect,shutter_kept,test_some,returned,returned,mass,mass]
  simp only [← Matrix.add_kronecker,← both_coordinates,Iso.back_add,Iso.back_sub,Iso.back_scale,
    Iso.back_identity,smul_add]
  congr 1
  abel

theorem quad_sum {T : Type} [AddCommMonoid T] (f : Bit × Bit → T) :
    (∑ i, f i) = f (0,0) + f (0,1) + (f (1,0) + f (1,1)) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
