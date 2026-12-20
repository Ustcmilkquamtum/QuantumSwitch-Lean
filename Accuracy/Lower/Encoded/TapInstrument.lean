import Accuracy.Lower.Encoded.ReadLabel
import QuantumSwitch.Circuits.Kraus

/-! # The two ordinary CP branch maps of a tunable query -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap

open Matrix QIT

variable {P : Probability} {k : ℕ} {X H : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (T : Tap P k X H)

def branch (A : Active k) : Bool → MatrixMap X X
  | false => MatrixMap.ofKraus (fun _ : Unit => T.step false 1)
  | true => MatrixMap.ofKraus (fun i => T.step true (A.kraus i))

omit [Fintype H] in
theorem branch_sum (A : Active k) (b : Bool) (ρ : CMatrix X) :
    T.branch A b ρ =
      ∑ e : Option (Index k), if b = e.isSome then
        T.step e.isSome (operations A e) * ρ * (T.step e.isSome (operations A e))ᴴ else 0 := by
  cases b <;> simp [branch,MatrixMap.ofKraus,Fintype.sum_option,operations]

theorem outcome (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (x : X) (l : Bit) (A : Active k)
    (b : Bool) (ρ : CMatrix X) :
    (measurement (T.receive hp hp' l) x).op b
      (((oracle P l A).prod (Channel.idChannel H)).map
        ((Channel.ofReferenceIsometry (T.prepare hp)).map ρ)) = T.branch A b ρ := by
  rw [Wires.prod_id_ofKraus H _ (oracle_map P l A),branch_sum]
  change (measurement (T.receive hp hp' l) x).op b
    (MatrixMap.ofKraus _ (MatrixMap.ofReferenceIsometry (T.prepare hp) ρ)) = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let K := Wires.keep H (gate P l e.isSome (operations A e))
  have he : K * ((T.prepare hp).matrix * ρ * (T.prepare hp).matrixᴴ) * Kᴴ =
      (K * (T.prepare hp).matrix) * ρ * (K * (T.prepare hp).matrix)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,show K * (T.prepare hp).matrix = _ from
    T.query_mul hp hp' l e.isSome (operations A e),measurement_mark]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded.Tap
