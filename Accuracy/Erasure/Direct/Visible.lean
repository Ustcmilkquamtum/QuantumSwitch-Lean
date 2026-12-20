import Accuracy.Erasure.Direct.Return
import Accuracy.Erasure.Direct.Private
import Accuracy.Erasure.Direct.Public

/-!
# The untouched first system is the stopped visible state

The suffix is trace preserving for each early history, even when that
history has very small weight. The equalities below are for unnormalized
blocks. No division by a history probability is needed.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Wires Score

variable {T E W H : Register} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]

theorem between_apply (M : CMatrix ((W × H) × T))
    (t u : T) (h k : H) (x y : W) :
    (Program.between H (wait W T)).map M ((t,h),x) ((u,k),y) =
      M ((x,h),t) ((y,k),u) := by
  change (Channel.reindex (Program.exchangeRight T W H)).map
    (extend H (wait W T).map ((Channel.reindex (Program.exchangeRight W H T)).map M))
    ((t,h),x) ((u,k),y) = _
  rw [reindex_entry, extend_apply, wait, reindex_entry]
  change (Channel.reindex (Program.exchangeRight W H T)).map M
    ((x,t),h) ((y,u),k) = _
  rw [reindex_entry]
  rfl

theorem suffix_trace (L : Channel (T × H) W) (M : CMatrix ((W × H) × T)) (x y : W) :
    ∑ w : W, (suffix L).map M (w,x) (w,y) =
      ∑ h : H, ∑ t : T, M ((x,h),t) ((y,h),t) := by
  let N := (Program.between H (wait W T)).map M
  change ∑ w : W, extend W L.map N (w,x) (w,y) = _
  simp only [extend_apply]
  change (L.map (cut N x y)).trace = _
  rw [L.tracePreserving, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun t _ => between_apply M t t h h x y

theorem reference_comp {A B C : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (L : MatrixMap B C) (G : MatrixMap A B) (P : Matrix A I ℂ)
    (i j : I) (x y : C) :
    reference (L.comp G) P (i,x) (j,y) =
      L (Matrix.of fun a b => reference G P (i,a) (j,b)) x y := by
  unfold reference
  change extend I (L.comp G) (vector P * (vector P)ᴴ) (x,i) (y,j) = _
  rw [extend_comp, LinearMap.comp_apply, extend_apply]
  rfl

theorem public_resume (G : Z → Matrix ((T × E) × H) T ℂ)
    (L : Channel (T × H) (T × E)) (P : Matrix T I ℂ) (t : T) :
    publicPart (T := T) (E := E)
      (reference (resume (T := T) (E := E) (H := H) G L) (send P t)) =
        visible (split (T := T) (E := E) (H := H) G P) := by
  have hs (z : Z) (x : (T × E) × H) (u : T) (i : I) :
      (keep T (G z) * send P t) (x,u) i = if u = t then (G z * P) x i else 0 := by
    rw [keep_mul_apply]
    by_cases hu : u = t <;> simp [send, hu, Matrix.mul_apply]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [public_apply]
  simp only [resume, reference_comp, suffix_trace (W := T.tensor E) L]
  simp only [Matrix.of_apply, extend_family, reference_kraus, Matrix.sum_apply, Cut.pure, hs]
  simp only [apply_ite, star_zero, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hi (u : T) (z : ℂ) : (if u = t then if u = t then z else 0 else 0) =
      (if u = t then z else 0) := by by_cases h : u = t <;> simp [h]
  conv_lhs => simp only [hi, Fintype.sum_ite_eq']
  conv_rhs => rw [visible, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,
    publicRows, Matrix.of_apply, split, sheet, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, id_eq]
  rw [Finset.sum_comm (f := fun z a => ∑ h, (G z * P) ((x,a),h) i *
    star ((G z * P) ((y,a),h) j))]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end QuantumSwitch.Accuracy.Erasure.Direct
