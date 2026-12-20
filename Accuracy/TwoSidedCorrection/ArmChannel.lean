import Accuracy.TwoSidedCorrection.Arm
import QuantumSwitch.Channels.Wires

/-!
# Running a two-query arm on channels

The first channel is used with a memory independent of the second
channel's output. Kraus labels of the initial and first channels are
summed independently, and the intervening gates preserve coherence.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Routing

open Matrix QIT Wires
open scoped Kronecker

noncomputable section

variable {I P X Y Q Z O M N R S U : Type}
  [Fintype I] [Fintype P] [Fintype X] [Fintype Y] [Fintype Q] [Fintype Z] [Fintype O]
  [Fintype M] [Fintype N] [Fintype R] [Fintype S] [Fintype U]
  [DecidableEq I] [DecidableEq P] [DecidableEq X] [DecidableEq Y] [DecidableEq Q]
  [DecidableEq Z] [DecidableEq O] [DecidableEq M] [DecidableEq N]

theorem compose_kraus {A : Channel I X} {B : Channel X Y} {K : R → Matrix X I ℂ}
    {L : S → Matrix Y X ℂ} (ha : A.map = MatrixMap.ofKraus K)
    (hb : B.map = MatrixMap.ofKraus L) :
    (B.comp A).map = MatrixMap.ofKraus (fun p : R × S => L p.2 * K p.1) := by
  change B.map.comp A.map = _
  rw [ha, hb, MatrixMap.ofKraus_comp_ofKraus]

theorem kraus_align {K : R → Matrix Y X ℂ} {L : S → Matrix Y X ℂ}
    (e : R ≃ S) (h : ∀ i, K i = L (e i)) :
    MatrixMap.ofKraus K = MatrixMap.ofKraus L := by
  apply LinearMap.ext
  intro ρ
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, h]
  exact Equiv.sum_comp e (fun i => L i * ρ * (L i)ᴴ)

theorem iso_action (V : ReferenceIsometry X Y) (ρ : CMatrix X) :
    (Channel.ofReferenceIsometry V).map ρ = V.matrix * ρ * V.matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply _ _

namespace Arm

def first (a : Arm X Y Q Z O M N) (B : Channel I X) (A : Channel Q Q) : Channel I (Z × N) :=
  (Channel.ofReferenceIsometry a.between).comp
    ((A.prod (Channel.idChannel M)).comp ((Channel.ofReferenceIsometry a.before).comp B))

def evaluate (a : Arm X Y Q Z O M N) (B : Channel I X) (A : Channel Q Q)
    (F : Channel Y P) (D : Channel Z O) : Channel I P :=
  F.comp ((Channel.ofReferenceIsometry a.after).comp
    ((D.prod (Channel.idChannel N)).comp (a.first B A)))

theorem first_kraus (a : Arm X Y Q Z O M N)
    {B : Channel I X} {A : Channel Q Q} {K : R → Matrix X I ℂ} {L : S → Matrix Q Q ℂ}
    (hb : B.map = MatrixMap.ofKraus K) (ha : A.map = MatrixMap.ofKraus L) :
    (a.first B A).map = MatrixMap.ofKraus (fun p : R × S =>
      a.between.matrix * (keep M (L p.2) * (a.before.matrix * K p.1))) := by
  have h := post_isometry (compose_kraus (post_isometry hb (iso_action a.before))
    (prod_id_ofKraus M A ha)) (iso_action a.between)
  unfold first
  exact h

theorem evaluate_kraus (a : Arm X Y Q Z O M N)
    {B : Channel I X} {A : Channel Q Q} {F : Channel Y P}
    {K : R → Matrix X I ℂ} {L : S → Matrix Q Q ℂ} {J : U → Matrix P Y ℂ}
    (hb : B.map = MatrixMap.ofKraus K) (ha : A.map = MatrixMap.ofKraus L)
    (hf : F.map = MatrixMap.ofKraus J) (V : ReferenceIsometry Z O) :
    (a.evaluate B A F (Channel.ofReferenceIsometry V)).map =
      MatrixMap.ofKraus (fun p : (R × S) × U =>
        J p.2 * (a.fill (L p.1.2) V.matrix * K p.1.1)) := by
  have h := compose_kraus (post_isometry
    (post_isometry (a.first_kraus hb ha) (prod_id_isometry N V)) (iso_action a.after)) hf
  simpa only [evaluate, fill, keep, Matrix.kronecker, Matrix.mul_assoc] using h

end Arm

end

end QuantumSwitch.Accuracy.TwoSided.Routing
