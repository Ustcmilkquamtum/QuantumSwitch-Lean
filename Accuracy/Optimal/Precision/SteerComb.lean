import Accuracy.Optimal.Precision.FieldA

/-! # Budget control after the adaptive recording and output rearrangement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

def Sees (D : ℝ) : Prop :=
  ∀ (p : Trial K) (w : World k K) (I : Finset (Fin q)) (J : Readout k (S.Rest C a))
    (c e : Bit), c ≠ e →
      (∀ V, J.subBlock I c e (S.fixedField C a p w V) ≤ D*(k:ℝ)^3*load q k) ∧
      J.subWord I c e (S.fixedField C a p w) ≤ D*(q:ℝ)^2

theorem sees {A D z : ℝ} {k₀ : ℕ} (ha : 4 ≤ A) (h : SectionEstimate A D k₀)
    (hk : k₀ ≤ k) (hl : Real.sqrt k ≤ load q k)
    (hb : Fintype.card (Key K)*(6*(R:ℝ)) ≤ A*k*load q k)
    (hz : 0 ≤ z) (hz' : z ≤ 1/Real.sqrt (k*load q k)) (hg : Bound (z^2) (metric S.G))
    : S.Sees C a D := by
  intro p w I J c e he
  have hn : Bound 1 (1 : CMatrix (External k K)) := iso_bound (by simp)
  have hh := h.watched (by linarith) hk hl (S.campaign a) C (S.start a)
    S.G S.O (World.frames w) p (S.budget_valid _ ha hb) (S.protocol_valid _)
    hz hz' hg (Z := Register.of (External k K)) hn I (J.pre (S.regroup C a)
      (S.regroup_bound C a)) c e he
  rw [S.field_eq C a p w]
  constructor
  · intro V
    exact (J.subBlock_pre (Y := S.SeeAll C a) I (S.regroup C a) (S.regroup_bound C a)
      c e (S.allField C a p w V)).le.trans (hh.1 V)
  exact (J.subWord_pre (Y := S.SeeAll C a) I (S.regroup C a) (S.regroup_bound C a)
    c e (S.allField_regular C a p w)).le.trans hh.2

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
