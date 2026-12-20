import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Channels.Append
import QuantumSwitch.Channels.WireMaps

/-!
# Two forward uses of a fixed unitary extension

Each initialized call attaches a fresh ancilla. The memory between calls
can retain the entire first environment. Both identities are pointwise,
so the same extension can be selected by one hidden draw.
-/

namespace QuantumSwitch.Extension

open QIT Matrix Wires

noncomputable section

variable {T E F R P : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  {A : Channel T T} (v : Dilation A E) (U : ReferenceIsometry (T × F) (T × E))
  (φ : PureVector F)

def initialized : Channel T (T × E) :=
  (Channel.ofReferenceIsometry U).comp (Channel.ofReferenceIsometry (appendPure T φ))

theorem forward (h : U.matrix * (appendPure T φ).matrix = v.iso.matrix) :
    initialized U φ = Channel.ofReferenceIsometry v.iso := by
  have hg : ∀ X, (Channel.ofReferenceIsometry (appendPure T φ)).map X =
      (appendPure T φ).matrix * X * (appendPure T φ).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (appendPure T φ)
  have hu : ∀ X, (Channel.ofReferenceIsometry U).map X = U.matrix * X * U.matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply U
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [initialized, comp_isometry hg hu, h]
  exact (MatrixMap.ofReferenceIsometry_apply _ _).symm

theorem two_forward (h : U.matrix * (appendPure T φ).matrix = v.iso.matrix)
    (M : Channel ((T × E) × R) (T × P)) :
    ((initialized U φ).prod (Channel.idChannel P)).comp
      (M.comp ((initialized U φ).prod (Channel.idChannel R))) = commonUse v.iso M := by
  rw [forward v U φ h]
  rfl

theorem referenced (h : U.matrix * (appendPure T φ).matrix = v.iso.matrix)
    (M : Channel ((T × E) × R) (T × P)) {S : Type} [Fintype S] [DecidableEq S]
    (ρ : State ((T × R) × S)) :
    ((((initialized U φ).prod (Channel.idChannel P)).comp
      (M.comp ((initialized U φ).prod (Channel.idChannel R)))).prod
      (Channel.idChannel S)).applyState ρ = DilationLaw.idealOutput M ρ v := by
  rw [two_forward v U φ h M]
  rfl

end

end QuantumSwitch.Extension
