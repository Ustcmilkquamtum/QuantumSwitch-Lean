import Accuracy.Optimal.Precision.Live
import Accuracy.Optimal.Precision.Deck

/-!
# Fitting one padded pair into a moment slot

A and B have separate private updates. Neither update can affect the
live circuit register. The intervening work matrix of the comb is
arbitrary. The private B operation may use all available A outcomes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 2048

abbrev ADevice (k K : ℕ) (M N : Register) :=
  Matrix (Release k × N) (Env k K × M) ℂ

abbrev BDevice (k K : ℕ) (N L : Register) :=
  Matrix L (Env k K × N) ℂ

namespace Round

variable {X Y M N L : Register} (P : Round (Device k K) X Y)

abbrev firstWire := Register.of (Port k K × P.R)

abbrev inMem (M : Register) := Register.of (Reset k K × P.R × M)
abbrev outMem (N : Register) := Register.of (P.R × N)

def firstCall (A : Box k K) (e : Env k K) :
    Matrix (Port k K × P.R) X ℂ :=
  (A e ⊗ₖ (1 : CMatrix P.R)) * P.U

def secondCall (B : Box k K) (e : Env k K) :
    Matrix Y (Port k K × P.R) ℂ :=
  P.D * ((B e ⊗ₖ (1 : CMatrix P.S)) * P.V)

theorem calls (A B : Box k K) (e f : Env k K) :
    P.secondCall B f * P.firstCall A e = P.apply (A e) (B f) := rfl

theorem secondCall_iso {B : Box k K} (hb : innerStep (T := Device k K) B B = 1) :
    ∑ e, (P.secondCall B e)ᴴ * P.secondCall B e = 1 :=
  Live.extend_iso (A := Device k K) (B := Device k K) (X := P.firstWire)
    (D := B) P.S hb P.isoV P.isoD

def prePerm (M : Register) :
    Code k K × P.inMem M ≃ (Reset k K × (Code k K × P.R)) × M where
  toFun p := ((p.2.1,p.1,p.2.2.1),p.2.2.2)
  invFun p := (p.1.2.1,p.1.1,p.1.2.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def enterPerm (M : Register) :
    Raw k × P.inMem M ≃ (Env k K × M) × P.R where
  toFun p := (((p.2.1,p.1),p.2.2.2),p.2.2.1)
  invFun p := (p.1.1.2,p.1.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def leavePerm (N : Register) :
    Release k × P.outMem N ≃ (Release k × N) × P.R where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def finishPerm (N : Register) :
    Rear k K (P.outMem N) ≃ (Port k K × P.R) × N where
  toFun p := (((p.1.1,p.1.2.1,p.2),p.1.2.2.1),p.1.2.2.2)
  invFun p := ((p.1.1.1,p.1.1.2.1,p.1.2,p.2),p.1.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def privateA (A : ADevice k K M N) : Instrument k (P.inMem M) (P.outMem N) :=
  Iso.perm (A ⊗ₖ (1 : CMatrix P.R)) (P.leavePerm N) (P.enterPerm M)

theorem privateA_iso {A : ADevice k K M N} (ha : Aᴴ * A = 1) :
    (P.privateA A)ᴴ * P.privateA A = 1 :=
  Iso.perm_iso (Iso.right _ ha) _ _

def afterB (B : Box k K) (J : BDevice k K N L) : Matrix (Y × L) (Rear k K (P.outMem N)) ℂ :=
  Iso.perm (Live.process (X := P.firstWire) (P.secondCall B) J)
    (Equiv.refl _) (P.finishPerm N)

theorem afterB_iso {B : Box k K} {J : BDevice k K N L}
    (hb : innerStep (T := Device k K) B B = 1) (hj : Jᴴ * J = 1) :
    (P.afterB B J)ᴴ * P.afterB B J = 1 :=
  Iso.perm_iso (Live.process_iso (X := P.firstWire) (P.secondCall_iso hb) hj) _ _

variable [NeZero k] [NeZero K]

def prepare (T : Links k K) (f : Reset k K) : Matrix (Code k K × P.R) X ℂ :=
  ((twist T * retract f) ⊗ₖ (1 : CMatrix P.R)) * P.U

theorem prepare_iso (T : Links k K) : ∑ f, (P.prepare T f)ᴴ * P.prepare T f = 1 := by
  have he : ∑ f : Reset k K, (twist T * retract f)ᴴ * (twist T * retract f) = 1 := by
    simp only [Iso.pull_chain (twist_iso T), retract_iso]
  have h := Live.extend_iso (A := Device k K) (B := Register.of (Code k K))
    (X := X) (Y := Register.of (Code k K × P.R)) P.R
    (D := fun f => twist T * retract f) (Q := (1 : CMatrix (Code k K × P.R)))
    he P.isoU (by simp)
  simpa [prepare,Live.extend] using h

def beforeA (T : Links k K) (M : Register) : Matrix (Code k K × P.inMem M) (X × M) ℂ :=
  Iso.perm (Iso.expose (P.prepare T) ⊗ₖ (1 : CMatrix M))
    (P.prePerm M) (Equiv.refl _)

theorem beforeA_iso (T : Links k K) (M : Register) :
    (P.beforeA T M)ᴴ * P.beforeA T M = 1 :=
  Iso.perm_iso (Iso.right _ (Iso.expose_iso (P.prepare_iso T))) _ _

abbrev route (T : Links k K) (B : Box k K) (A : ADevice k K M N)
    (J : BDevice k K N L) :
    Route k K (X.tensor M) (Y.tensor L) (P.inMem M) (P.outMem N) :=
  ⟨P.beforeA T M, P.privateA A, P.afterB B J⟩

theorem route_ready (T : Links k K) {B : Box k K} {A : ADevice k K M N}
    {J : BDevice k K N L} (ha : Aᴴ * A = 1) (hb : innerStep (T := Device k K) B B = 1)
    (hj : Jᴴ * J = 1) :
    (P.route T B A J).Ready :=
  ⟨P.beforeA_iso T M, P.privateA_iso ha, P.afterB_iso hb hj⟩

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
