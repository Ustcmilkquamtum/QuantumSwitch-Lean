import Accuracy.Lower.Encoded.Inside
import Accuracy.Lower.Encoded.Outside
import Accuracy.Lower.Encoded.Submetric

/-!
# Lifting the code circuit to the entire input space

Only the compressed input branch has any error. Its trace cannot
increase, even after adding a reference. Outside the code, a classical
control measurement and the two ordinary orders are exact.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open QuantumSwitch.Code (compress compress_cp encode outside outside_cp)
open scoped ComplexOrder MatrixOrder

variable {a b : Register} (V : ReferenceIsometry a b) (σ : State a) {n : ℕ}

theorem compress_op {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (T : ReferenceIsometry U W) : MatrixMap.TraceNonincreasingCP (compress T) := by
  refine ⟨compress_cp _,?_⟩
  intro X hX
  have hp := MatrixMap.isCompletelyPositive_mapsPositive _ (outside_cp T) X hX
  rw [← QuantumSwitch.Code.total T X,Complex.add_re]
  exact le_add_of_nonneg_right hp.trace_nonneg.1

def merge (d : SwitchCircuit a (n+1) (n+1)) (f : Bit → Layer b n) :
    SwitchCircuit b (n+1) (n+1) :=
  .branch (membership (a := a) (b := b) V) (fun
    | none => (useCode (a := a) (b := b) V σ d).post (Z := b.controlled)
        ((Channel.idChannel Bit).prod (encode V))
    | some c => f c)

theorem merge_run (d : SwitchCircuit a (n+1) (n+1)) (f : Bit → Layer b n)
    (hf : ∀ (c : Bit) (A B : Channel b b) (X : CMatrix b),
      (f c).run (linked (T := b) n A B) X =
        (encode (put c)).map ((order (T := b) A B c).map X))
    (A B : Channel a a) (X : CMatrix b.controlled) :
    ((merge V σ d f).output (reset V σ A) (reset V σ B)).map X =
      ((Channel.idChannel Bit).prod (encode V)).map
        ((d.output A B).map (compress (controlledIso V) X)) +
      complementary V (reset V σ A) (reset V σ B) X := by
  change (merge V σ d f).run (linked (T := b) n (reset V σ A) (reset V σ B)) X = _
  rw [merge,Circuit.run,LinearMap.sum_apply,Fintype.sum_option]
  congr 1
  · change ((useCode (a := a) (b := b) V σ d).post (Z := b.controlled)
        ((Channel.idChannel Bit).prod (encode V))).run
        (linked (T := b) n (reset V σ A) (reset V σ B))
        (compress (controlledIso V) X) = _
    rw [Circuit.run_post,LinearMap.comp_apply]
    unfold linked
    rw [useCode_run (a := a) (b := b) V σ d A B]
  · refine Finset.sum_congr rfl fun c _ => ?_
    change (f c).run (linked (T := b) n (reset V σ A) (reset V σ B))
        (outside V (compress (put c) X)) = _
    rw [hf,compress_put]

theorem lift_circuit (d : SwitchCircuit a (n+1) (n+1)) :
    ∃ c : SwitchCircuit b (n+1) (n+1), ∀ (A B : Channel a a) (ε : ℝ), 0 ≤ ε →
      CompleteBound (d.output A B) (qSwitch A B) ε →
      CompleteBound (c.output (reset V σ A) (reset V σ B))
        (qSwitch (reset V σ A) (reset V σ B)) ε := by
  choose f hf using outside_order b n ((encode V).applyState σ)
  refine ⟨merge V σ d f,?_⟩
  intro A B ε he hd
  have hh := hd.post ((Channel.idChannel Bit).prod (encode V))
  refine branch_error hh he _ (compress_op (controlledIso V)) (fun X => ?_)
  rw [merge_run V σ d f hf,reset_split,Wires.comp_map,Wires.comp_map]
  abel

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
