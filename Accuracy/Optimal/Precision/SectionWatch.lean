import Accuracy.Optimal.Precision.SectionEstimate
import Accuracy.Optimal.Precision.Steering

/-! # A fixed observation of any set of A sites in the purified comb -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

variable {A B z : ℝ} {k₀ : ℕ}

theorem SectionEstimate.watched (h : SectionEstimate A B k₀) (ha : 1 ≤ A)
    (hk : k₀ ≤ k) (hl : Real.sqrt k ≤ load q k)
    (R : Recording k K q) (C : Circuit k K (2*q)) (d : R.live 0)
    (G : Geometry k) (O : Angles k K) (F : Frames k K) (p : Trial K)
    (hp : R.HasBudget G d A) (hv : R.valid G)
    (hz : 0 ≤ z) (hz' : z ≤ 1/Real.sqrt (k*load q k)) (hg : Bound (z^2) (metric G))
    {Z : Register} {L : Matrix Z (External k K) ℂ} (hL : Bound 1 L)
    (I : Finset (Fin q)) (J : Readout k (R.outside C Z)) (c e : Bit) (hc : c ≠ e) :
    (∀ V, J.subBlock I c e (R.watched C d G O F p L V) ≤ B*(k:ℝ)^3*load q k) ∧
    J.subWord I c e (R.watched C d G O F p L) ≤ B*(q:ℝ)^2 := by
  obtain ⟨S⟩ := experiment_of_comb C
  let P := R.chain S.deck G O F (S.start R d p)
  let D : P.Split := R.split S.deck G O F (S.start R d p)
  have ht : Chain.DataBounds D A z :=
    ⟨ha,load_full hl,hz,hz',(S.start_weight R d p).le,
      R.controlled G d S O F p hp,R.local_bound S.deck O F (S.start R d p) hv hz hg ha⟩
  have hc' := h hk hl ht I (J.pre (S.finish R L) (S.finish_bound R hL)) c e hc
  rw [R.watched_eq C d G O F p S]
  constructor
  · intro V
    exact (J.subBlock_pre (Y := P.Last) I (S.finish R L) (S.finish_bound R hL)
      c e (P.run V)).le.trans (hc'.1 V)
  exact (J.subWord_pre (Y := P.Last) I (S.finish R L) (S.finish_bound R hL)
    c e (Readout.regular_run D)).le.trans hc'.2

end QuantumSwitch.Accuracy.Optimal.Precision
