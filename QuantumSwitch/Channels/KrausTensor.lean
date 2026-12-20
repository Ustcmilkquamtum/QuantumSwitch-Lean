import QuantumSwitch.Channels.KrausTransport
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Evaluating an open multilinear Kraus tensor

The matrix of a multilinear amplitude transforms the tensor product of
input Choi matrices by conjugation. The input families can even have
different index types. This gives representation independence for any
number of independently labelled slots.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.KrausTensor

variable {L T U : Type} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
  [Fintype U] [DecidableEq U]

abbrev Amplitude (L T U : Type) :=
  MultilinearMap ℂ (fun _ : L => CMatrix T) (CMatrix U)

def tensorVec (K : L → CMatrix T) : (L → T × T) → ℂ :=
  fun x => ∏ i, K i (x i).2 (x i).1

def coeff (F : Amplitude L T U) : Matrix (U × U) (L → T × T) ℂ :=
  Matrix.of fun u x => F (fun i => Matrix.single (x i).2 (x i).1 1) u.2 u.1

private theorem expand (K : CMatrix T) : K =
    ∑ x : T × T, K x.2 x.1 • Matrix.single x.2 x.1 (1 : ℂ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact MatrixMap.map_eq_sum_single (LinearMap.id : MatrixMap T T) K

omit [Fintype U] [DecidableEq U] in
theorem eval (F : Amplitude L T U) (K : L → CMatrix T) :
    (coeff F).mulVec (tensorVec K) = inputFirstVec (F K) := by
  let g (i : L) (x : T × T) := K i x.2 x.1 • Matrix.single x.2 x.1 (1 : ℂ)
  have hk : K = (fun i => ∑ x, g i x) := funext fun i => expand (K i)
  have e : F K = ∑ x : L → T × T, tensorVec K x •
      F (fun i => Matrix.single (x i).2 (x i).1 1) := by
    exact (congrArg F hk).trans <| (F.map_sum g).trans <|
      Finset.sum_congr rfl fun x _ => F.map_smul_univ
        (fun i => K i (x i).2 (x i).1) (fun i => Matrix.single (x i).2 (x i).1 1)
  rw [e]
  funext u
  simp only [Matrix.mulVec, dotProduct, coeff, Matrix.of_apply, inputFirstVec,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {I : L → Type} [∀ i, Fintype (I i)] (K : ∀ i, I i → CMatrix T)

def jointChoi (A : L → MatrixMap T T) : CMatrix (L → T × T) :=
  Matrix.of fun x y => ∏ i, MatrixMap.choi (A i) (x i) (y i)

theorem jointChoi_kraus :
    jointChoi (fun i => MatrixMap.ofKraus (K i)) =
      ∑ k : ∀ i, I i, rankOneMatrix (tensorVec (fun i => K i (k i))) := by
  ext x y
  simp only [jointChoi, Matrix.of_apply, MatrixMap.choi_ofKraus, Matrix.sum_apply,
    Matrix.vecMulVec_apply, rankOneMatrix, tensorVec, Fintype.prod_sum,
    Finset.prod_mul_distrib, star_prod]

theorem choi (F : Amplitude L T U) :
    MatrixMap.choi (MatrixMap.ofKraus (fun k : ∀ i, I i => F (fun i => K i (k i)))) =
      coeff F * jointChoi (fun i => MatrixMap.ofKraus (K i)) * (coeff F)ᴴ := by
  rw [MatrixMap.choi_ofKraus, jointChoi_kraus, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change rankOneMatrix (inputFirstVec (F (fun i => K i (k i)))) = _
  rw [← eval, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]

theorem congr {J : L → Type} [∀ i, Fintype (J i)] (D : ∀ i, J i → CMatrix T)
    (h : ∀ i, MatrixMap.ofKraus (K i) = MatrixMap.ofKraus (D i)) (F : Amplitude L T U) :
    MatrixMap.ofKraus (fun k : ∀ i, I i => F (fun i => K i (k i))) =
    MatrixMap.ofKraus (fun k : ∀ i, J i => F (fun i => D i (k i))) := by
  apply MatrixMap.choi_inj
  rw [choi, choi, funext h]

end QuantumSwitch.KrausTensor
