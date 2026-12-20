import Accuracy.Lower.FlagWindow.Support

/-!
# Charging the clean-position tests to subsets of physical times
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open Young.Orbit

variable {n s k : ℕ} (e : Fin s ↪o Fin n)

def place : Subsets s k ↪ Subsets n k where
  toFun a := ⟨a.val.map e.toEmbedding, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [Finset.card_map,subset_card]⟩⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

theorem placed_order (a : Subsets s k) :
    (enumerate a).trans e = enumerate (place e a) := by
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨enumerate a i, enumerate_mem _ _,rfl⟩

def allowed (active : Finset (Fin n)) (k : ℕ) : Finset (Subsets n k) :=
  Finset.univ.filter fun S => S.val ⊆ active

theorem include_physical (active : Finset (Fin n)) (he : ∀ i, e i ∈ active)
    (w : (Fin k ↪o Fin n) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ S : Subsets s k, w ((enumerate S).trans e) ≤ ∑ S ∈ allowed active k, w (enumerate S) := by
  have h : Finset.univ.map (place e (k := k)) ⊆ allowed active k := by
    intro S hS
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    exact he i
  have hh := Finset.sum_le_sum_of_subset_of_nonneg h
    (f := fun S => w (enumerate S)) (fun S _ _ => hw _)
  rw [Finset.sum_map] at hh
  simpa only [placed_order] using hh

variable {T X Y : Register} {R E Z : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype E] [DecidableEq E] [Nonempty E] [Fintype Z] {a : ℝ}
    (c : Comb T X Y n) (ι : R ↪ E) (v : Space c E Z → ℂ)

theorem sublist (active : Finset (Fin n)) (he : ∀ i, e i ∈ active)
    {M : CMatrix (Words k R)} {Q : CMatrix (Words s R)}
    (h : Tests a Finset.univ M) (hq : IsTest Q)
    (hc : ∀ g, Commute Q (wires R s g))
    (hr : LinearMap.range Q.toLin' ≤ symmetrySpan (wires R s) a k) :
    weight (lift c ι e Q v) ≤
      ∑ S ∈ allowed active k, weight (lift c ι (enumerate S) M v) := by
  let P := fun S : Subsets s k => onChosen (enumerate S) M
  have hp : ∀ S, Tests a S.val (P S) := fun S => tests_subset S h
  refine (lift_sum_le c ι e v hq (fun S => (hp S).toIsTest)
    (central_bound hp hq hc hr)).trans ?_
  refine le_trans ?_ (include_physical e active he
    (fun f => weight (lift c ι f M v)) (fun _ => weight_nonneg _))
  exact Finset.sum_le_sum fun S _ => subset_le (enumerate S) c ι e M v

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
