import QIT.Channels.Diamond

/-! # Uniform trace-distance error for all finite references -/

open QIT
noncomputable section
namespace QuantumSwitch

/-- The operational half-diamond guarantee. In particular the reference
is not required to be a product with the control or target. -/
def CompleteBound {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Channel X Y) (ε : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S],
    Channel.AncillaTraceDistanceBound (r := S) Φ Ψ ε

theorem CompleteBound.mono {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Φ Ψ : Channel X Y} {ε ε' : ℝ} (h : CompleteBound Φ Ψ ε) (hle : ε ≤ ε') :
    CompleteBound Φ Ψ ε' := fun S _ _ ρ => (h S ρ).trans hle

end QuantumSwitch
