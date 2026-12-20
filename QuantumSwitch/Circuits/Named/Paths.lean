import QuantumSwitch.Circuits.Named.Normalize

/-!
# Isolating one ordered path

An ordinary circuit may have several private outcomes giving the same
ordered list of queried names. We sum those outcomes, obtaining the map
for that list. A test with zero maps at all mismatched queries separates
this contribution without a normalization factor.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

namespace Circuit

def path {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω)
    (l : List S) (F : Filling p) : MatrixMap X Y :=
  match c with
  | finish D => D.map
  | query s _ H next =>
    if l.head? = some s then (next.path l.tail F).comp (extend H (F s)) else 0
  | branch M next => ∑ i, ((next i).path l F).comp (M.op i)

/-- Only the first inventory-length entries of the list are read. -/
def isolate (l : List S) (F : Filling p) : Test p :=
  fun h s => if l[h.length]? = some s then F s else 0

theorem isolate_after (l : List S) (F : Filling p) (s : S) :
    (isolate l F).after s = isolate l.tail F := by
  funext h t
  have e : l[(s :: h).length]? = l.tail[h.length]? := by cases l <;> simp
  exact congrArg (fun a : Option S => if a = some t then F t else 0) e

theorem isolate_nil (l : List S) (F : Filling p) (s : S) :
    isolate l F [] s = if l.head? = some s then F s else 0 := by
  cases l <;> simp [isolate]

theorem test_isolate (c : Circuit p X Y Ω) (l : List S) (F : Filling p) :
    c.test (isolate l F) = c.path l F := by
  induction c generalizing l with
  | finish => rfl
  | query s _ H next ih =>
    rw [test,path,isolate_after,ih,isolate_nil]
    split
    · rfl
    · apply LinearMap.ext
      intro ρ
      have hz : extend H (0 : MatrixMap (p s).input (p s).output) ρ = 0 := by
        ext i j
        rw [extend_apply]
        rfl
      rw [LinearMap.comp_apply, hz, map_zero]
      rfl
  | branch M next ih =>
    rw [test,path]
    exact Finset.sum_congr rfl fun i _ => by rw [ih]

/-- The same tree preserves the contribution of every list of names
under every independent filling, with every finite reference. -/
theorem path_normalization (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ (l : List S) (F : Filling p) (R : Register),
      extend R (d.toCircuit.path l F) = extend R (c.path l F) := by
  obtain ⟨d,h⟩ := c.normalize
  refine ⟨d,fun l F R => ?_⟩
  rw [← test_isolate, ← test_isolate, Named.test_toCircuit, h]

end Circuit
end QuantumSwitch
