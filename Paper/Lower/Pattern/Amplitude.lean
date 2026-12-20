import Paper.Lower.Environment.Embedding
import QuantumSwitch.Haar.Bivariate

/-!
# Holomorphic extension of a chronological comb to free slot matrices
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open scoped Kronecker

variable {T X Y H : Register} {n : ℕ} {E K : Type}

abbrev Var (E K : Type) := (E × K) ⊕ (E × K)
abbrev Mat (E K S : Type) := Matrix S S (BiPoly E K)

def prepend (U : Matrix (T × H) X ℂ) (M : Mat E K T) :
    Matrix (T × H) X (BiPoly E K) :=
  (M ⊗ₖ (1 : Mat E K H)) * U.map MvPolynomial.C

/-- This uses the same chronology and memories as Comb.amp, now over
the polynomial ring. In particular no conjugate entries appear. -/
def amp {X Y : Register} {n : ℕ} (c : Comb T X Y n) (A : Fin n → Mat E K T) :
    c.env → Matrix Y X (BiPoly E K) :=
  match c with
  | .finish _ D _ => fun k => (D k).map MvPolynomial.C
  | .step H U _ t => fun k =>
    amp t (fun i => A i.succ) k * prepend (H := H) U (A 0)

@[simp] theorem value_const (W V : Matrix E K ℂ) (z : ℂ) :
    bvalue W V (MvPolynomial.C z) = z := MvPolynomial.aeval_C _ _

theorem prepend_value (W V : Matrix E K ℂ) (U : Matrix (T × H) X ℂ) (M : Mat E K T) :
    (prepend U M).map (bvalue W V) =
      ((M.map (bvalue W V)) ⊗ₖ (1 : CMatrix H)) * U := by
  ext a x
  simp [prepend,Matrix.mul_apply,Matrix.one_apply,apply_ite]

theorem amp_value (W V : Matrix E K ℂ) (c : Comb T X Y n) (A : Fin n → Mat E K T)
    (k : c.env) :
    (amp c A k).map (bvalue W V) = c.amp (fun i => (A i).map (bvalue W V)) k := by
  induction c with
  | finish H D hD =>
    ext a x
    simp [amp, Comb.amp]
  | step H U hU t ih =>
    simp only [amp, Comb.amp]
    have h := ih (fun i => A i.succ) k
    rw [← h, ← prepend_value W V U (A 0)]
    ext a x
    simp [Matrix.mul_apply]

theorem prepend_zero (U : Matrix (T × H) X ℂ) : prepend U (0 : Mat E K T) = 0 := by
  ext a x
  simp [prepend, Matrix.mul_apply]

theorem amp_zero (c : Comb T X Y n) (A : Fin n → Mat E K T) (k : c.env)
    {p : Fin n} (hp : A p = 0) : amp c A k = 0 := by
  induction c with
  | finish H D hD => exact Fin.elim0 p
  | step H U hU t ih =>
    simp only [amp]
    cases p using Fin.cases with
    | zero => rw [hp,prepend_zero,Matrix.mul_zero]
    | succ p => rw [ih (fun i => A i.succ) k (p := p) hp,Matrix.zero_mul]

theorem prepend_hom (U : Matrix (T × H) X ℂ) (M : Mat E K T) {m l : ℕ}
    (hm : ∀ x y, BiHom m l (M x y)) (a : T × H) (z : X) :
    BiHom m l (prepend U M a z) := by
  rw [prepend,Matrix.mul_apply]
  refine BiHom.sum _ fun i _ => ?_
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.map_apply]
  split
  · rw [mul_one]
    simpa using (hm a.1 i.1).mul (BiHom.const (E := E) (K := K) (U i z))
  · rw [mul_zero,zero_mul]; exact BiHom.zero _ _

theorem amp_hom (c : Comb T X Y n) (A : Fin n → Mat E K T) (k : c.env)
    (m l : Fin n → ℕ) (hm : ∀ i x y, BiHom (m i) (l i) (A i x y)) (a : Y) (z : X) :
    BiHom (∑ i, m i) (∑ i, l i) (amp c A k a z) := by
  induction c with
  | finish H D hD =>
    simp [amp,BiHom.const]
  | step H U hU t ih =>
    simp only [amp]
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,add_comm (m 0),add_comm (l 0)]
    refine BiHom.sum _ fun i _ => ?_
    exact (ih (fun j => A j.succ) k (fun j => m j.succ) (fun j => l j.succ)
      (fun j => hm j.succ) a i).mul (prepend_hom U (A 0) (hm 0) i z)

end

end QuantumSwitch.Paper.Lower.Pattern
