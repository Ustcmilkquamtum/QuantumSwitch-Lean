import Accuracy.Lower.Encoded.Spectator

/-!
# The two live queries when both program banks have already been prepared
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped Kronecker

variable {P : Probability} {k : ℕ} [NeZero k] {S R : Type}
    [DecidableEq S] [Fintype R] [DecidableEq R]

omit [NeZero k] in
theorem discard_program (ρ : CMatrix (View k)) (σ : State R) :
    (Channel.traceOutRight (View k) R).map (ρ ⊗ₖ σ.matrix) = ρ := by
  change partialTraceB (Matrix.kronecker ρ σ.matrix) = _
  rw [partialTraceB_kronecker,State.trace_eq_one,matrixScale_one]

theorem live_programs (h₀ : 0 < P.p) (h : P.p ≤ 1/4) (s t : S) (hst : s ≠ t)
    (r : R) (read : Channel (View k × R) (View k)) :
    ∃ d : Driver k (.of (View k × R)) (Live k) {s,t},
      ∀ (F : S → Box k) (A B : Active k), F s = oracle P 0 A → F t = oracle P 1 B →
      ∀ (σ : State R) (ρ : CMatrix (View k)),
      (Program.decode (d.channel F) σ).map ρ =
        singles h A B ρ + (Program.decode read σ).map (pass P ρ) := by
  let z : Code k := ((neither,neither),0)
  let x : View k × R := ((0,z),r)
  let X := Register.of (View k × R)
  let drop := Channel.traceOutRight (View k) R
  obtain ⟨p,hp⟩ := pad (Live k) (insert t (∅ : Finset S)) z
  let a := p.pre (X := X) drop
  let b : Driver k X (Live k) (∅ : Finset S) := .finish drop
  let c : Driver k X (Live k) (∅ : Finset S) := .finish read
  let next := ((tapB P h k).spectator R).node h₀ h x 1 t (Finset.notMem_empty _)
    (fun y => if y then b else c)
  let d := ((tapA P k).spectator R).node h₀ h x 0 s (show s ∉ insert t (∅ : Finset S) by simpa using hst)
    (fun y => if y then a else next)
  refine ⟨d,?_⟩
  intro F A B he₀ he₁ σ ρ
  rw [Program.decode_map]
  change d.run (fill F) (ρ ⊗ₖ σ.matrix) = _
  unfold d next
  rw [Tap.run_node _ _ _ _ _ _ _ _ F A he₀]
  simp only [ite_true,Bool.false_eq_true,ite_false,Tap.spectator_branch]
  rw [Tap.run_node _ _ _ _ _ _ _ _ F B he₁]
  simp only [ite_true,Bool.false_eq_true,ite_false,Tap.spectator_branch,
    a,Circuit.run_pre,LinearMap.comp_apply,hp,b,c,Circuit.run,drop,
    discard_program,pass_eq,singles,Program.decode_map,Matrix.kronecker,add_assoc]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
