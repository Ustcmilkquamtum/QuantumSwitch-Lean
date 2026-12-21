import Accuracy.Optimal.Precision.EpochPay
import Accuracy.Optimal.Precision.PaidSignal
import Accuracy.Optimal.Precision.Steering

/-! # Direction-dependent tests on the uncompressed A tape -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

namespace Setting
open Capture Target
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

abbrev Evidence := WireOut k K × Hidden k (S.privateSpace C a)
abbrev Rest := Register.of (WireOut k K × (S.campaign a).End × C.env × Fin k)

def dropTape : S.Evidence C a ≃ Tape k q × S.Rest C a where
  toFun u := (u.2.1.1,u.1,u.2.1.2.1,u.2.1.2.2,u.2.2)
  invFun i := (i.2.1,(i.1,i.2.2.1,i.2.2.2.1),i.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def observe (J : Readout k (S.Rest C a)) (z : J.labels) :
    Matrix (Tape k q × J.dest z) (S.Evidence C a) ℂ :=
  Iso.perm ((1 : CMatrix (Tape k q)) ⊗ₖ J.K z) (Equiv.refl _) (S.dropTape C a)

def directed (J : Readout k (S.Rest C a))
    (f : Fin k → Film k K (S.Evidence C a)) :=
  ∑ z, (Film.act (S.observe C a J z) (∑ y, conj (J.dir z y) • f y)).mass

variable (p : Trial K) (I : Finset (Fin q)) (c e : Bit)

def aRow (l m : Pair k) : Film k K (S.Evidence C a) :=
  ∑ s ∈ I, latent (((S.paid C a c e).left s l m) ⊗ₖ (1 : CMatrix (Fin k)))
    ((S.capture C a).wave S.G S.O p).field

def vRow (l : Pair k) : Film k K (S.Evidence C a) :=
  (k:ℂ)⁻¹ • ∑ s ∈ I, ∑ m, latent (((S.paid C a c e).left s l m) ⊗ₖ (1 : CMatrix (Fin k)))
    (((S.capture C a).wave S.G S.O p).pulse (World.A K) c e m)

def HasRows (D : ℝ) : Prop :=
  ∀ (p : Trial K) (I : Finset (Fin q)) (c e : Bit), c ≠ e →
    ∀ J : Readout k (S.Rest C a),
      (∑ x, ∑ m, S.directed C a J (fun y => S.aRow C a p I c e (x,y) m)) ≤
        D*(k:ℝ)^3*load q k ∧
      (∑ x, S.directed C a J (fun y => S.vRow C a p I c e (x,y))) ≤
        D*(k:ℝ)^2*load q k^2

end Setting

def DirectedRows : Prop :=
  ∀ A : ℝ, 4 ≤ A → ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ,
    ∀ {k K q R : ℕ} [NeZero k] [NeZero K], k₀ ≤ k → Real.sqrt k ≤ load q k →
      Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k →
      ∀ (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K),
      ∀ z : ℝ, 0 ≤ z → z ≤ 1/Real.sqrt (k*load q k) → Bound (z^2) (metric S.G) →
        S.HasRows C a (‖fee K S.B‖^2*B)

end QuantumSwitch.Accuracy.Optimal.Precision
