import Accuracy.Cut.Channel
import Accuracy.Cut.Span

/-!
# Entrywise homogeneous amplitudes on every adaptive erasure history
-/

open Matrix QIT
open scoped Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T X Y Z R : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T) {m q : ℕ}

theorem span_data_head {f : RawWord I m} (h : f ∈ span I m q) (a b : T) :
    (fun K L z => f K L z * (V.matrix * K * V.matrixᴴ) a b) ∈ span I m (q+1) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply span_sum
  intro j
  apply span_sum
  intro i
  simp only [← mul_assoc]
  exact span_mul (span_data (span_mul h (V.matrix a i)) i j) _

theorem span_loss_head {f : RawWord I m} (h : f ∈ span I m q) (a b : T) :
    (fun K L (z : Words (m+1) I) =>
      f K L (fun i => z i.succ) * (Matrix.single e (z 0) (1 : ℂ) * L * V.matrixᴴ) a b)
      ∈ span I (m+1) q := by
  have he (u : I) (L : CMatrix I) (j : I) :
      (Matrix.single e u (1 : ℂ) * L) a j = L u j * (if e = a then 1 else 0) := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]
  have he' (u : I) (L : CMatrix I) :
      (Matrix.single e u (1 : ℂ) * L * V.matrixᴴ) a b =
        ∑ j, L u j * (if e = a then 1 else 0) * V.matrixᴴ j b := by
    rw [Matrix.mul_apply]
    simp only [he]
  simp only [he', Finset.mul_sum]
  apply span_sum
  intro j
  simp only [← mul_assoc]
  exact span_mul (span_mul (span_loss h j) _) _

theorem right_kron {A B C : Type} [Fintype B] [Fintype C] (U : Matrix A (B × C) ℂ)
    (M : CMatrix B) (N : CMatrix C) (i : A) (j : B × C) :
    (U * (M ⊗ₖ N)) i j = ∑ r, U i r * M r.1 j.1 * N r.2 j.2 := by
  simp [Matrix.mul_apply, mul_assoc]

theorem Path.homogeneous (d : Path T X Y) (y : Y) (x : X) :
    (fun K L z => d.eval (trial V e K L) z y x) ∈ span I d.m d.q := by
  induction d with
  | done => exact constant_mem _
  | pre U p ih =>
    change (fun K L z => (p.eval (trial V e K L) z * U) y x) ∈ span I p.m p.q
    simp only [Matrix.mul_apply]
    apply span_sum
    intro r
    exact span_mul (ih y r) _
  | @extra R Y p ih =>
    change (fun K L z => (p.eval (trial V e K L) z *
      (Code.perp V ⊗ₖ (1 : CMatrix R))) y x) ∈ span I p.m p.q
    simp only [Matrix.mul_apply]
    apply span_sum
    intro r
    exact span_mul (ih y r) _
  | @data R Y p ih =>
    change (fun K L z => (p.eval (trial V e K L) z *
      ((V.matrix * K * V.matrixᴴ) ⊗ₖ (1 : CMatrix R))) y x) ∈ span I p.m (p.q+1)
    simp only [right_kron]
    apply span_sum
    intro r
    exact span_mul (span_data_head V (ih y r) r.1 x.1) _
  | @loss R Y p ih =>
    change (fun K L (z : Words (p.m+1) I) =>
      (p.eval (trial V e K L) (fun i => z i.succ) *
      ((Matrix.single e (z 0) (1 : ℂ) * L * V.matrixᴴ) ⊗ₖ (1 : CMatrix R))) y x)
      ∈ span I (p.m+1) p.q
    simp only [right_kron]
    apply span_sum
    intro r
    exact span_mul (span_loss_head V e (ih y r) r.1 x.1) _

theorem Path.contract (d : Path T X Y) {A B : Type} (P : Matrix A Y ℂ)
    (Q : Matrix X B ℂ) (a : A) (b : B) :
    (fun K L z => (P * d.eval (trial V e K L) z * Q) a b) ∈ span I d.m d.q := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply span_sum
  intro x
  apply span_sum
  intro y
  exact span_mul (Submodule.smul_mem _ (P a y) (d.homogeneous V e y x)) _

end QuantumSwitch.Accuracy.Cut
