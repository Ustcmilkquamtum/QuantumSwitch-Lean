import Accuracy.Optimal.Precision.BellPrice.Bill

/-! # Adding the row estimates over the Bell half and the pulse label -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open Double
variable (p : Trial K) (I : Finset (Fin q)) (b d : Bit) (T : Finset (Fin q))
    {P : CMatrix (Tape k q)} (hp : 0 ≤ P)
    (hm : ∀ (x : Fin k) (v : Fin k → ℂ), weight v = 1 →
      (cutMark I b d x v)ᴴ * cutMark I b d x v ≤ P ⊗ₖ (1 : CMatrix (Fin k)))

theorem input_mass : (S.packet C a p).field.mass ≤ 1 :=
  Film.mass_le fun w => (S.state_mass C a (World.frames w) p).le

def charge (P : CMatrix (Tape k q)) (u : Film k K (S.Evidence C a)) :=
  (u.duet (Film.act (liftPrice S C a P) u)).re

def pulseCharge (P : CMatrix (Tape k q)) :=
  ∑ g, S.charge C a P ((S.packet C a p).pulse (World.B K) b d g)

include hp hm in
theorem whole_uRow :
    (∑ t ∈ T, ∑ x, ∑ y, ∑ z, ((S.uRow C a p I b d (x,y)).duet
      (Film.act (S.Bline C a 0 t y z) (S.uRow C a p I b d (x,z)))).re) ≤
      ((k:ℝ)^2+T.card) * (k * (‖fee K S.B‖^2 * S.charge C a P (S.packet C a p).field)) := by
  rw [Finset.sum_comm]
  have h (x : Fin k) := S.inputRow_bill C a I b d x T hp (hm x) (S.packet C a p).field
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,charge]
  ring

include hp hm in
theorem whole_wRow :
    (∑ t ∈ T, ∑ x, ∑ g, ∑ y, ∑ z, ((S.wRow C a p I b d (x,y) g).duet
      (Film.act (S.Bline C a 0 t y z) (S.wRow C a p I b d (x,z) g))).re) ≤
      ((k:ℝ)^2+T.card) * (k * (‖fee K S.B‖^2 * S.pulseCharge C a p b d P)) := by
  have h (x : Fin k) (g : Pair k) := S.inputRow_bill C a I b d x T hp (hm x)
    ((S.packet C a p).pulse (World.B K) b d g)
  rw [Finset.sum_comm]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => Finset.sum_le_sum (s := Finset.univ) fun g _ => h x g)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    charge,pulseCharge,← Finset.mul_sum]
  ring


end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
