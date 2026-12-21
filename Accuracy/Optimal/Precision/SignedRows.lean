import Accuracy.Optimal.Precision.SlotSums
import Accuracy.Optimal.Precision.DirectedBell
import Accuracy.Optimal.Precision.DarkCost
import Accuracy.Optimal.Precision.Signed
import Accuracy.Optimal.Precision.Reduction

/-! # The two directional rows carrying the outside reference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)
  (p : Trial K) (I : Finset (Fin q)) (c e : Bit)

def uRow (l : Pair k) : Film k K (S.Evidence C a) :=
  ∑ s ∈ I, Film.act (S.rowA C a c e s l) (S.packet C a p).field

def wRow (l g : Pair k) : Film k K (S.Evidence C a) :=
  ∑ s ∈ I, Film.act (S.rowA C a c e s l) ((S.packet C a p).pulse (World.B K) c e g)

def HasSignedRows (D : ℝ) : Prop :=
  ∀ (p : Trial K) (I : Finset (Fin q)) (c e : Bit), c ≠ e →
  ∀ T : Finset (Fin q),
    (∑ t ∈ T, ∑ x, ∑ y, ∑ z, ((S.uRow C a p I c e (x,y)).duet
      (Film.act (S.Bline C a 0 t y z) (S.uRow C a p I c e (x,z)))).re) ≤
        ((k:ℝ)^2+T.card) * (D*(k+load q k)) ∧
    (∑ t ∈ T, ∑ x, ∑ g, ∑ y, ∑ z, ((S.wRow C a p I c e (x,y) g).duet
      (Film.act (S.Bline C a 0 t y z) (S.wRow C a p I c e (x,z) g))).re) ≤
        ((k:ℝ)^2+T.card) * (D*q*k*(k+load q k))

end Setting

def SignedRows (K : ℕ) [NeZero K] (c B : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∃ k₀ : ℕ,
    ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → Real.sqrt k ≤ load q k →
    ∀ (S : Setting k K q (radius k q c)), S.c = c → S.B = B →
    Prior.Allowed S.O (price q k) S.G →
    ∀ (C : Circuit k K (2*q)) (a : Tag K), S.HasSignedRows C a D

end QuantumSwitch.Accuracy.Optimal.Precision
