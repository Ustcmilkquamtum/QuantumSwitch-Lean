import Accuracy.Lower.Encoded.Split
import Accuracy.Lower.Encoded.Submetric

/-!
# Composing the conditional decoder with the two singleton instruments

The branches that finish early consume all unused queries on dummy
registers. The quality bound is inherited from the conditional decoder.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {P : Probability} {ε : ℝ}

def passMap (P : Probability) : MatrixMap (View k) (View k) :=
  MatrixMap.ofKraus (fun _ : Unit => attenuate (residue P))

theorem pass_apply (P : Probability) (ρ : CMatrix (View k)) :
    passMap P ρ = pass P ρ := by simp [passMap,MatrixMap.ofKraus,pass]

theorem pass_op (h : P.p ≤ 1/4) (A B : Active k) :
    MatrixMap.TraceNonincreasingCP (passMap (k := k) P) := by
  refine ⟨MatrixMap.ofKraus_completelyPositive _,?_⟩
  intro ρ hρ
  have hp (T : Tap P k (View k) Address) (F : Active k) (b : Bool) :
      MatrixMap.IsCompletelyPositive (T.branch F b) := by
    cases b <;> exact MatrixMap.ofKraus_completelyPositive _
  have hh (T : Tap P k (View k) Address) (F : Active k) (b : Bool)
      (X : CMatrix (View k)) (hx : X.PosSemidef) : (T.branch F b X).PosSemidef :=
    MatrixMap.isCompletelyPositive_mapsPositive _ (hp T F b) X hx
  have h₁ := hh (tapA P k) A true ρ hρ
  have h₂ := hh (tapB P h k) B true _ (hh (tapA P k) A false ρ hρ)
  have hs : 0 ≤ (singles h A B ρ).trace.re := (h₁.add h₂).trace_nonneg.1
  have he := (qSwitch (oracle P 0 A) (oracle P 1 B)).tracePreserving ρ
  rw [exact_split h,Matrix.trace_add,Channel.tracePreserving] at he
  rw [pass_apply,← he,Complex.add_re]
  exact le_add_of_nonneg_left hs

theorem complete_live (h : P.p ≤ 1/4) (A B : Active k) {F G : Channel (View k) (View k)}
    (hf : ∀ ρ, F.map ρ = singles h A B ρ + G.map (pass P ρ))
    (hg : CompleteBound G (target (conditional P h) A B) ε) (he : 0 ≤ ε) :
    CompleteBound F (qSwitch (oracle P 0 A) (oracle P 1 B)) ε := by
  refine branch_error hg he _ (pass_op h A B) (fun ρ => ?_)
  rw [hf,exact_split h,pass_apply]
  abel

variable {S : Type} [DecidableEq S] {Ω : Finset S}

abbrev Live (k : ℕ) := Register.of (View k)

theorem singleton_calls [NeZero k] (h₀ : 0 < P.p) (h : P.p ≤ 1/4)
    (s t : S) (hs : s ∉ insert t Ω) (ht : t ∉ Ω) (D : Driver k (Live k) (Live k) Ω) :
    ∃ c : Driver k (Live k) (Live k) (insert s (insert t Ω)),
      ∀ (F : S → Box k) (A B : Active k), F s = oracle P 0 A → F t = oracle P 1 B →
        ∀ ε : ℝ, 0 ≤ ε → CompleteBound (D.channel F) (target (conditional P h) A B) ε →
        CompleteBound (c.channel F) (qSwitch (oracle P 0 A) (oracle P 1 B)) ε := by
  let z : Code k := ((neither,neither),0)
  let x : View k := (0,z)
  obtain ⟨a,ha⟩ := pad (Live k) (insert t Ω) z
  obtain ⟨b,hb⟩ := pad (Live k) Ω z
  let next := (tapB P h k).node h₀ h x 1 t ht (fun y => if y then b else D)
  let c := (tapA P k).node h₀ h x 0 s hs (fun y => if y then a else next)
  refine ⟨c,?_⟩
  intro F A B he₀ he₁ ε hε hg
  refine complete_live h A B ?_ hg hε
  intro ρ
  change c.run (fill F) ρ = singles h A B ρ + D.run (fill F) (pass P ρ)
  unfold c next
  rw [Tap.run_node _ _ _ _ _ _ _ _ F A he₀]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [ha,Tap.run_node _ _ _ _ _ _ _ _ F B he₁]
  simp only [ite_true,Bool.false_eq_true,ite_false,hb,pass_eq,singles,add_assoc]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
