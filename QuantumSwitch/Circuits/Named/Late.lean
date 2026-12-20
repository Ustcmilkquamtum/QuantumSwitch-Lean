import QuantumSwitch.Circuits.Named.Blocks

/-!
# Ordinary names after the handoff

Lifting or removing the tag on each remaining name leaves the quantum
memory, adaptive branches, and all tested output maps unchanged.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Intervention

open Circuit Function

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {T W X Y : Register} {Ω : Finset S} {Δ : Finset (Option S)}

def ports (p : S → Ports) (T W : Register) : Option S → Ports
  | none => ⟨W,T⟩
  | some s => p s

def plug (A : Filling p) (F : MatrixMap W T) : Filling (ports p T W)
  | none => F
  | some s => A s

theorem tag_insert (s : S) :
    (insert s Ω).map Embedding.some = insert (some s) (Ω.map Embedding.some) := by
  ext t
  cases t <;> simp

theorem all_insert (s : S) :
    (insert s Ω).insertNone = insert (some s) Ω.insertNone := by
  ext t
  cases t <;> simp

theorem all_none (Ω : Finset S) :
    Ω.insertNone = insert none (Ω.map Embedding.some) := by
  ext t
  cases t <;> simp

theorem drop_insert (s : S) :
    (insert (some s) Δ).eraseNone = insert s Δ.eraseNone := by
  ext t
  simp

theorem drop_none (Δ : Finset (Option S)) :
    (insert none Δ).eraseNone = Δ.eraseNone := by
  ext t
  simp

def Late (c : Circuit p X Y Ω) (b : Circuit (ports p T W) X Y Δ) : Prop :=
  ∀ (A : Filling p) (F : MatrixMap W T), b.run (plug A F) = c.run A

theorem lift_late (T W : Register) (c : Circuit p X Y Ω) :
    ∃ b : Circuit (ports p T W) X Y (Ω.map Embedding.some), Late c b := by
  induction c with
  | finish D =>
    rw [Finset.map_empty]
    exact ⟨.finish D, fun _ _ => rfl⟩
  | query s hs H next ih =>
    obtain ⟨b,hb⟩ := ih
    rw [tag_insert]
    refine ⟨.query (some s) (by simpa using hs) H b, fun A F => ?_⟩
    exact congrArg (fun L : MatrixMap ((p s).output × H) _ => L.comp (extend H (A s))) (hb A F)
  | branch M next ih =>
    choose b hb using ih
    refine ⟨.branch M b, fun A F => ?_⟩
    rw [run, run]
    exact Finset.sum_congr rfl fun i _ => by rw [hb i A F]

theorem recover_late (b : Circuit (ports p T W) X Y Δ) (h : none ∉ Δ) :
    ∃ c : Circuit p X Y Δ.eraseNone, Late c b := by
  induction b with
  | finish D =>
    rw [Finset.eraseNone_empty]
    exact ⟨.finish D, fun _ _ => rfl⟩
  | query s hs H next ih =>
    cases s with
    | none => exact (h (Finset.mem_insert_self _ _)).elim
    | some s =>
      obtain ⟨c,hc⟩ := ih (fun h' => h (Finset.mem_insert_of_mem h'))
      rw [drop_insert]
      refine ⟨.query s (by simpa using hs) H c, fun A F => ?_⟩
      exact congrArg (fun L : MatrixMap ((p s).output × H) _ => L.comp (extend H (A s))) (hc A F)
  | branch M next ih =>
    choose c hc using fun i => ih i h
    refine ⟨.branch M c, fun A F => ?_⟩
    rw [run, run]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i A F]

end QuantumSwitch.Intervention
