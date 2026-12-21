import Accuracy.Optimal.Sectors.Square

/-! # Commutation of occupation and both oriented quadratic generators -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable (R : WordAct (Data k) H) (c e : Bit)

def occupation : CMatrix H := R.gen 1

theorem occupation_commutes (i j : Data k) : Commute (occupation R) (R.unit i j) := by
  apply sub_eq_zero.mp
  rw [occupation,WordAct.unit,R.lie,Matrix.one_mul,Matrix.mul_one,sub_self,map_zero]

theorem diagonal_paired (x i j : Data k) :
    Commute (R.unit x x) ((R.unit i j)ᴴ * R.unit i j) := by
  rw [WordAct.unit_adj]
  have he : R.unit x x * (R.unit j i * R.unit i j) -
      R.unit j i * R.unit i j * R.unit x x =
      (R.unit x x * R.unit j i - R.unit j i * R.unit x x) * R.unit i j +
      R.unit j i * (R.unit x x * R.unit i j - R.unit i j * R.unit x x) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  apply sub_eq_zero.mp
  rw [he,R.unit_lie,R.unit_lie]
  by_cases hi : i = x <;> by_cases hj : j = x
  · subst i j; simp
  · subst i; simp [hj,Ne.symm hj]
  · subst j; simp [hi,Ne.symm hi]
  · simp [hi,Ne.symm hi,hj,Ne.symm hj]

theorem diagonal_commute (x : Data k) :
    Commute (R.unit x x) (square R c e) :=
  Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    diagonal_paired R x _ _

theorem orientation_commutes : Commute (square R c e) (square R e c) := by
  have hd : square R e c - square R c e =
      ∑ i, ∑ j, (R.unit (c,i) (c,i) - R.unit (e,j) (e,j)) := by
    rw [square_reverse,square]
    simp only [WordAct.unit_adj,← Finset.sum_sub_distrib,WordAct.unit_lie,ite_true]
  have hc : Commute (square R c e) (square R e c - square R c e) := by
    rw [hd]
    exact Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      (diagonal_commute R c e _).symm.sub_right (diagonal_commute R c e _).symm
  simpa only [sub_add_cancel] using hc.add_right (Commute.refl (square R c e))

theorem cross_commutes (C : Couple k H) (s : Bool) (i j : Bit) :
    Commute (square (C.side s) c e) (square (C.side (!s)) i j) := by
  exact square_commute i j fun a b =>
    (square_commute c e (fun u v => (C.independent s u v a b).symm)).symm

end QuantumSwitch.Accuracy.Optimal.Sectors
