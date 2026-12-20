import Accuracy.Erasure.Direct.Average
import Accuracy.Erasure.Direct.Timing

/-!
# The ideal timing test vanishes draw by draw

The common-draw isometry acts on both inputs. Restoring data and dummy
order then gives the very same amplitude, including both environments.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Wires Score

variable {I : Type} [Fintype I] [DecidableEq I] {T E : Register}

def send (P : Matrix T I ℂ) (t : T) : Matrix (T × T) I ℂ :=
  Matrix.of fun x i => if x.2 = t then P x.1 i else 0

def hold (P : Matrix T I ℂ) (t : T) : Matrix (T × T) I ℂ :=
  Matrix.of fun x i => if x.1 = t then P x.2 i else 0

omit [DecidableEq I] in
theorem send_mass (P : Matrix T I ℂ) (t : T) : mass (send P t) = mass P := by
  simp [mass_abs, send, Fintype.sum_prod_type, Finset.sum_ite_irrel, apply_ite]

omit [DecidableEq I] in
theorem hold_mass (P : Matrix T I ℂ) (t : T) : mass (hold P t) = mass P := by
  simp [mass_abs, hold, Fintype.sum_prod_type, Finset.sum_ite_irrel, apply_ite]

def paired (V : ReferenceIsometry T (T × E)) : Matrix ((T × E) × (T × E)) (T × T) ℂ :=
  keep (T × E) V.matrix *
    ((ReferenceIsometry.ofEquiv (Equiv.prodComm (T × E) T)).matrix * keep T V.matrix)

theorem paired_apply (V : ReferenceIsometry T (T × E)) (x y : T × E) (a b : T) :
    paired V (x,y) (a,b) = V.matrix x b * V.matrix y a := by
  rw [paired, keep_mul_apply]
  simp [rewire_mul_apply, mul_ite]

theorem paired_map (V : ReferenceIsometry T (T × E)) :
    (commonUse V (wait (T.tensor E) T)).map = MatrixMap.ofKraus (fun _ : Unit => paired V) := by
  apply LinearMap.ext
  intro ρ
  have hm : ∀ X, (wait (T.tensor E) T).map X =
      (ReferenceIsometry.ofEquiv (Equiv.prodComm (T × E) T)).matrix * X *
        (ReferenceIsometry.ofEquiv (Equiv.prodComm (T × E) T)).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply _
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique]
  exact comp_isometry (comp_isometry (prod_id_isometry T V) hm)
    (prod_id_isometry (T × E) V) ρ

omit [Fintype I] [DecidableEq I] in
theorem paired_send (V : ReferenceIsometry T (T × E)) (P : Matrix T I ℂ) (t : T)
    (x y : T × E) (i : I) :
    (paired V * send P t) (x,y) i = V.matrix x t * (V.matrix * P) y i := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, send, paired_apply, mul_ite, Finset.mul_sum,
    mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem paired_hold (V : ReferenceIsometry T (T × E)) (P : Matrix T I ℂ) (t : T)
    (x y : T × E) (i : I) :
    (paired V * hold P t) (x,y) i = V.matrix y t * (V.matrix * P) x i := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, hold, paired_apply, mul_ite, Finset.mul_sum,
    Finset.sum_ite_irrel, mul_assoc, mul_left_comm]

theorem timing_ideal (V : ReferenceIsometry T (T × E)) (P : Matrix T I ℂ) (t : T) :
    (negative I (Equiv.prodComm (T × E) (T × E)) *
      reference (commonUse V (wait (T.tensor E) T)).map (tag (send P t) (hold P t))).trace = 0 := by
  rw [paired_map, reference_kraus, Fintype.sum_unique, timing_probability]
  have h : paired V * send P t =
      (paired V * hold P t).submatrix (Equiv.prodComm (T × E) (T × E)) id := by
    ext ⟨x,y⟩ i
    exact (paired_send V P t x y i).trans (paired_hold V P t y x i).symm
  rw [h, sub_self, Cut.pure_trace, Matrix.zero_mul, Matrix.trace_zero, mul_zero]

end QuantumSwitch.Accuracy.Erasure.Direct
