import Accuracy.Optimal.Moderate.Passage

/-!
# Cancelling an unmodified suffix

A coherent expression after a given time is an arbitrary vector at
that time followed by the original private processing. No assumptions
on earlier slots enter its norm or inner-product identity.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

theorem pair_of_norm {X Y : Type} [Fintype X] [Fintype Y] (L : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (W : Submodule ℂ (X → ℂ)) (h : ∀ v ∈ W, weight (L v) = weight v)
    {u v : X → ℂ} (hu : u ∈ W) (hv : v ∈ W) :
    overlap (L u) (L v) = overlap u v := by
  have e (z : ℂ) : overlap (L (u+z • v)) (L (u+z • v)) =
      overlap (u+z • v) (u+z • v) := by
    rw [overlap_self,overlap_self,h _ (W.add_mem hu (W.smul_mem _ hv))]
  simp only [map_add,map_smul,overlap_add_left,overlap_add_right,overlap_smul_left,
    overlap_smul_right] at e
  simp only [overlap_self,h _ hu,h _ hv] at e
  have ha := e 1
  have hb := e Complex.I
  rw [map_one] at ha
  rw [Complex.conj_I] at hb
  linear_combination ha / 2 - Complex.I / 2 * hb +
    (overlap (L u) (L v) - overlap (L v) (L u) - overlap u v + overlap v u) / 2 *
      Complex.I_sq

namespace Flow

variable [NeZero k] {F G : Flow M C} {D : Fin n → Geometry k}

def coherent (M : Machine k n) (C : Protocol k n) (D : Fin n → Geometry k) (m : ℕ) :
    Submodule ℂ (Flow M C) where
  carrier := {F | ∀ s : Fin n, m ≤ s.val →
    let E := Ensemble.run M C D s.val
    F E ∈ E.good s ∧ F (E.advance s (D s)) = E.passage s (D s) (F E)}
  zero_mem' s _ := by simp
  add_mem' {F G} hF hG s h := by
    refine ⟨Submodule.add_mem _ (hF s h).1 (hG s h).1,?_⟩
    rw [Pi.add_apply,Pi.add_apply,map_add,(hF s h).2,(hG s h).2]
  smul_mem' a F hF s h := by
    refine ⟨Submodule.smul_mem _ _ (hF s h).1,?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,(hF s h).2]

theorem base_coherent (M : Machine k n) (D : Fin n → Geometry k)
    (v : State C) (m : ℕ) : base M v ∈ coherent M C D m := by
  intro s _
  refine ⟨fun i => ⟨?_,?_⟩,rfl⟩
  · exact Ensemble.scan_vacant _ _ _ (Ensemble.chronology n s.val)
      (by rw [Ensemble.mem_chronology]; exact Nat.lt_irrefl _) i v
  · exact Ensemble.scan_ready _ _ _ (Ensemble.chronology n s.val) i s v

theorem later (hF : F ∈ coherent M C D m) (h : m ≤ r) : F ∈ coherent M C D r :=
  fun s hs => hF s (h.trans hs)

theorem suffix (hF : F ∈ coherent M C D m) (hG : G ∈ coherent M C D m)
    (hm : m ≤ r) (hr : r ≤ n) :
    overlap (F (Ensemble.run M C D r)) (G (Ensemble.run M C D r)) =
      overlap (F (Ensemble.run M C D m)) (G (Ensemble.run M C D m)) := by
  induction r,hm using Nat.le_induction with
  | base => rfl
  | succ r hm ih =>
    let s : Fin n := ⟨r,hr⟩
    rw [Ensemble.run_succ _ _ _ hr,← ih (Nat.le_of_succ_le hr)]
    have hf := hF s hm
    have hg := hG s hm
    dsimp only [s] at hf hg
    rw [hf.2,hg.2]
    exact pair_of_norm _ _ (fun _ h => Ensemble.pass_weight (D s) h) hf.1 hg.1

theorem suffix_weight (hF : F ∈ coherent M C D m) (hm : m ≤ r) (hr : r ≤ n) :
    weight (F (Ensemble.run M C D r)) = weight (F (Ensemble.run M C D m)) := by
  apply Complex.ofReal_injective
  rw [← overlap_self,← overlap_self]
  exact suffix hF hF hm hr

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
