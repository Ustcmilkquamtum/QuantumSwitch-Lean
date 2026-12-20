import Accuracy.Blocks.Lower
import Accuracy.Blocks.Upper

/-!
# Accuracy note, Theorem S3.1, two consecutive runs of queries

A fixed order is required on each classical history. The unrestricted
choice of which block comes first is represented by a branching circuit,
with no requirement that its initial instrument be input independent.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut

inductive Order where
  | initial
  | left
  | right

def Allowed {T : Register} {M N : ℕ} (o : Order) (c : SwitchCircuit T M N) : Prop :=
  match o with
  | .initial => Consecutive label c
  | .left => Prescribed label c
  | .right => Prescribed (other label) c

theorem Allowed.consecutive {T : Register} {M N : ℕ} {o : Order} {c : SwitchCircuit T M N}
    (h : Allowed o c) : Consecutive label c := by
  cases o with
  | initial => exact h
  | left => exact Blocks.consecutive h
  | right => exact (consecutive_other label c).mp (Blocks.consecutive h)

def Feasible (o : Order) (T : Register) (ε : ℝ) (q : ℕ) :=
  ∃ M N, q = M+N ∧ ∃ c : SwitchCircuit T M N, Allowed o c ∧ c.Simulates ε

def cost (o : Order) (T : Register) (ε : ℝ) := minimumCost (Feasible o T ε)

theorem upper {T : Register} [Nonempty T] {ε : ℝ} (o : Order)
    (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ q, Feasible o T ε q ∧ q ≤ Upper.budget (Fintype.card T) ε := by
  obtain ⟨q,hq,⟨c,hc,hc'⟩,d,hd,hd'⟩ := both hd hε
  refine ⟨q+1,?_,hq⟩
  cases o with
  | initial => exact ⟨q,1,rfl,c,consecutive hc,hc'⟩
  | left => exact ⟨q,1,rfl,c,hc,hc'⟩
  | right => exact ⟨1,q,Nat.add_comm q 1,d,hd,hd'⟩

theorem uniform :
    ∃ b : ℝ, 0 < b ∧ ∀ (o : Order) (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ q : ℕ, cost o T ε = (q : ℕ∞) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (q : ℝ) ∧
          (q : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε := by
  obtain ⟨b,hb,hL⟩ := circuit
  refine ⟨b,hb,?_⟩
  intro o T _ hd ε hε he
  obtain ⟨r,hr,hr'⟩ := upper o hd hε
  obtain ⟨q,⟨M,N,hq,c,hc,hc'⟩,hm⟩ := minimumCost_attained
    (P := Feasible o T ε) ⟨r,hr⟩
  have hqr : (q : ℕ∞) ≤ r := hm ▸ minimumCost_le hr
  have hq' : q ≤ Upper.budget (Fintype.card T) ε := (ENat.natCast_le_natCast.mp hqr).trans hr'
  refine ⟨q,hm,?_,(Nat.cast_le.mpr hq').trans (Upper.budget_bound hd hε (by linarith))⟩
  rw [hq]
  exact hL T hd c hc.consecutive hc' hε he

end QuantumSwitch.Accuracy.Blocks
