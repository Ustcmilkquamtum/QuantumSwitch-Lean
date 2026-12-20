import Accuracy.Lower.Frame.MatrixDerivative
import Accuracy.Lower.Frame.DifferentiateWord

/-!
# Differentiating the horizontal projection

The equations X P = 0 and P X† = 0 determine the derivative without
differentiating the inverse Gram matrix explicitly. As X† is
anti-holomorphic, the variation of P lies in the range of X†.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian
open scoped ComplexConjugate

section Abstract

variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {X : (I → ℂ) → Matrix U V ℂ} {x : I → ℂ}

theorem projection_regular (h : FullRows (X x)) (hf : EntryRegular X x)
    (ha : EntryRegular (fun y => (X y)ᴴ) x) :
    EntryRegular (fun y => nullProjector (X y)) x :=
  (EntryRegular.const _ _).sub ((ha.mul ((hf.mul ha).inv h)).mul hf)

omit [DecidableEq V] in
theorem full_near (h : FullRows (X x)) (hf : EntryRegular X x)
    (ha : EntryRegular (fun y => (X y)ᴴ) x) :
    ∀ᶠ y in nhds x, FullRows (X y) := by
  have hc := (hf.mul ha).det.continuousAt
  filter_upwards [hc.eventually_ne (IsUnit.ne_zero h)] with y hy
  exact isUnit_iff_ne_zero.mpr hy

theorem matWir_projection [DecidableEq I] (i : I)
    (h : FullRows (X x)) (hf : EntryRegular X x)
    (ha : EntryRegular (fun y => (X y)ᴴ) x)
    (hd : matWir i (fun y => (X y)ᴴ) x = 0) :
    matWir i (fun y => nullProjector (X y)) x =
      -(rightInverse (X x) * matWir i X x * nullProjector (X x)) := by
  let P := fun y => nullProjector (X y)
  let B := fun y => (X y * (X y)ᴴ)⁻¹ * X y
  have hp : EntryRegular P x := projection_regular h hf ha
  have hb : EntryRegular B x := ((hf.mul ha).inv h).mul hf
  have he : P = fun y => 1 - (X y)ᴴ * B y := by
    funext y
    unfold P B
    rw [nullProjector,rightInverse,Matrix.mul_assoc]
  have hv : P x * matWir i P x = 0 := by
    conv => lhs; rhs; rw [he,matWir_sub _ (EntryRegular.const _ x) (ha.mul hb),
      matWir_const,matWir_mul i ha hb,hd,Matrix.zero_mul,zero_add,zero_sub]
    rw [Matrix.mul_neg,← Matrix.mul_assoc]
    change -(nullProjector (X x) * (X x)ᴴ * matWir i B x) = 0
    rw [h.adjoint_horizontal,Matrix.zero_mul,neg_zero]
  have hw : X x * matWir i P x = -(matWir i X x * P x) := by
    have hz : (fun y => X y * P y) =ᶠ[nhds x] (fun _ => 0) :=
      (full_near h hf ha).mono (fun _ hy => hy.horizontal)
    have hm := matWir_congr i hz
    rw [matWir_mul _ hf hp,matWir_const] at hm
    exact eq_neg_of_add_eq_zero_right hm
  change (1 - rightInverse (X x) * X x) * matWir i P x = 0 at hv
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hw,Matrix.mul_neg,
    ← Matrix.mul_assoc,sub_eq_zero] at hv
  exact hv

end Abstract

variable {h k : ℕ} {x : Sample h k}

theorem sample_entry_regular (x : Sample h k) : EntryRegular sampled x :=
  fun a b => (sampled_regular a b).contDiffAt

theorem adjoint_entry_regular (x : Sample h k) :
    EntryRegular (fun y => (sampled y)ᴴ) x :=
  fun a b => (sampled_conj_regular b a).contDiffAt

theorem projection_entry_regular (hx : FullRows (sampled x)) :
    EntryRegular (fun y => nullProjector (sampled y)) x :=
  projection_regular hx (sample_entry_regular x) (adjoint_entry_regular x)

theorem matWir_sampled (p : Pair h) (r : Pair k) (x : Sample h k) :
    matWir (p,r) sampled x = Matrix.single p r (scale k : ℂ) := by
  ext u s
  simp [matWir,wir_sampled,Matrix.single_apply,eq_comm]

theorem matWir_adjoint (p : Pair h) (r : Pair k) (x : Sample h k) :
    matWir (p,r) (fun y => (sampled y)ᴴ) x = 0 := by
  ext s u
  exact wir_sampled_conj p u r s x

theorem projection_diagonal (hx : FullRows (sampled x)) (p : Pair h) (i r : Pair k) :
    wir (p,r) (fun y => nullProjector (sampled y) i r) x =
      -((scale k : ℂ) * rightInverse (sampled x) i p) * nullProjector (sampled x) r r := by
  change matWir (p,r) (fun y => nullProjector (sampled y)) x i r = _
  rw [matWir_projection _ hx (sample_entry_regular x) (adjoint_entry_regular x)
    (matWir_adjoint p r x),matWir_sampled]
  simp [Matrix.mul_apply,Matrix.single_apply,mul_ite,ite_and,mul_comm]

theorem projection_divergence (hx : FullRows (sampled x)) (p : Pair h) (i : Pair k) :
    (∑ r, wir (p,r) (fun y => nullProjector (sampled y) i r) x) =
      -((scale k : ℂ) * rightInverse (sampled x) i p) * (nullProjector (sampled x)).trace := by
  simp only [projection_diagonal hx,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]

end QuantumSwitch.Accuracy.Lower.Frame
