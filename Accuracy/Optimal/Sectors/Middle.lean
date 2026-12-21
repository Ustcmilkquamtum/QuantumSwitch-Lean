import Accuracy.Optimal.Sectors.Open
import Accuracy.Optimal.Sectors.TestB

/-! # Both frame choices at cuts inside a pair -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

/-- When B is fixed, its adjoint recovers the A-completed cut. -/
theorem Supports.recover {f : FrameFn k n Y} {g : FrameFn k n X}
    (h : Supports f A T) {D : Matrix Y X ℂ} (hi : Dᴴ * D = 1)
    (he : ∀ V, f V = carry D (g V)) :
    Supports g A T := by
  have hg : memory Dᴴ f = g := funext fun V => carry_strip hi (he V)
  rw [← hg]
  exact h.post ((iso_contract hi).adjoint zero_le_one)

/-- When A is fixed, the polynomial probes see an isometry applied to
the previous cut. Tape tests are pulled from the next completed pair
using the actual, pointwise isometric B call. -/
theorem Supports.insert {f : FrameFn k n X} {g : FrameFn k (n+1) Y}
    {u : FrameFn k (n+1) Z} (h : Supports f A T) (hu : Supports u A T)
    {M : Matrix (Release k × Y) X ℂ} (hm : Mᴴ * M = 1)
    (hg : ∀ V, g V = append M (f V)) {D : Basis k → Matrix Z Y ℂ}
    (hi : ∀ V, (D V)ᴴ * D V = 1) (he : ∀ V, u V = carry (D V) (g V)) :
    Supports g A T := by
  obtain ⟨F,rfl,hF⟩ := h
  obtain ⟨U,rfl,hU⟩ := hu
  refine ⟨fun G => append M (F G),funext fun V => (hg V).symm,
    ⟨hF.large,hF.full,append_poly M hF.polynomial,?_,?_,?_,?_,?_⟩⟩
  · intro V
    rw [append_weight hm]
    exact hF.weight V
  · intro a V t ht hb
    have hv : g V = append M (F V.val) := hg V
    rw [← hv]
    exact (recover_energy (hi V) (he V) a t).trans (hU.count a V ht hb)
  · intro a V B hB
    have hv : g V = append M (F V.val) := hg V
    rw [← hv,Axes.act]
    exact (recover_weight (hi V) (he V) _).trans (hU.record a V hB)
  · intro V B hB
    rw [append_weight hm]
    exact hF.tests V hB
  intro V w hw
  rw [append_weight hm]
  exact hF.line V hw

open Precision

set_option synthInstance.maxSize 32768
variable {K R : ℕ} [NeZero k] [NeZero K] {E : Register}

variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)


theorem pair_support_A (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hj : J.valid G) (h : J.HasBudget G d A) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / Real.sqrt (load q k)) (hg : Bound (z^2) (metric G))
    (i : Fin (q+1)) :
    Supports ((pair J D d v G O F false).fieldAt i) A (load q k) := by
  have hh := incident_A J D d v G O F (by linarith only [ha]) hT hv hj h hz hz' hg
  exact ⟨fun g => (J.split D G O F (J.start D d v)).value g i,
    funext fun V => (J.split D G O F (J.start D d v)).value_basis V i,
    hh.calibrated ha i⟩

theorem pair_support_B (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (h : J.HasBudget G d A) (i : Fin (q+1)) :
    Supports ((pair J D d v G O F true).fieldAt i) A (load q k) :=
  ⟨Second.beam J D d v G O F i,funext fun V => Second.beam_basis J D d v G O F V i,
    calibrated_B J D d v G O F ha hT hv h i⟩

theorem between_A (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hj : J.valid G) (h : J.HasBudget G d A) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / Real.sqrt (load q k)) (hg : Bound (z^2) (metric G))
    (s : Fin q) : Supports (between J D d v G O F false s) A (load q k) := by
  have hh := pair_support_A J D d v G O F ha hT hv hj h hz hz' hg s.succ
  exact hh.recover (D:=(D.gate s).closed (boxB F) (J.B s))
    (closed_iso (D.gate s) (boxB_iso F) (J.isoB s))
    (fun V => pair_next J D d v G O F false V s)

theorem between_B (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (h : J.HasBudget G d A) (s : Fin q) :
    Supports (between J D d v G O F true s) A (load q k) := by
  have hh := pair_support_B J D d v G O F ha hT hv h
  exact (hh s.castSucc).insert (hh s.succ)
    (M:=(D.gate s).opened (boxA G O F) (J.A s))
    (opened_iso (D.gate s) (boxA_iso G O F) (J.isoA s))
    (fun _ => rfl) (D:=fun V => (D.gate s).closed (boxB (scene F true V)) (J.B s))
    (fun V => closed_iso (D.gate s) (boxB_iso (scene F true V)) (J.isoB s))
    (fun V => pair_next J D d v G O F true V s)

end QuantumSwitch.Accuracy.Optimal.Sectors
