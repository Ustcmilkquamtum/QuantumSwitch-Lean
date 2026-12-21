import Accuracy.Optimal.Sectors.Instant
import Accuracy.Optimal.Sectors.Exact

/-! # Occupation, first-row and quadratic tails for both frames -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768

variable {K : ℕ} [NeZero k] [NeZero K] {α β : ℝ} {E : Register}

theorem setup_support (hα : 0 < α) (hα' : α ≤ 1/2) (hβ : 1 ≤ β)
    (hL : 1 ≤ load q k) (G : Geometry k) (O : Angles k K) (hO : CalibrationCode O α β)
    (hg : ‖metric G‖ ≤ z) (hz : z ≤ small (monitorCost K α) / Real.sqrt (load q k))
    (D : Deck (Device k K) X Y E q) (v : D.live 0 → ℂ) (hv : weight v ≤ 1)
    (F : Frames k K) (a : Fin q → Option (Tag K)) (b : Bool) (i : Instant q) :
    Supports (physical D v F (setup G O hα hα' hβ hO hL) a b i) (monitorCost K α)
      (load q k) := by
  have hc := (constants (monitorCost_ge K α)).2.1
  have hh := hz.trans (div_le_div_of_nonneg_right
    (hc.trans (show (1:ℝ)/4 ≤ 1 by norm_num)) (Real.sqrt_nonneg _))
  exact physical_support D v F (setup G O hα hα' hβ hO hL) a
    (monitorCost_ge K α) hL hv (monitor_bound K hα hL) (hg.trans hh) b i

/-- A cut may include additional fixed processing of the remaining
systems. Any number of unused recording slots may be omitted. -/
theorem after_memory (hα : 0 < α) (hα' : α ≤ 1/2) (hβ : 1 ≤ β)
    (hL : 1 ≤ load q k) (G : Geometry k) (O : Angles k K) (hO : CalibrationCode O α β)
    (hg : ‖metric G‖ ≤ z) (hz : z ≤ small (monitorCost K α) / Real.sqrt (load q k))
    (D : Deck (Device k K) X Y E q) (v : D.live 0 → ℂ) (hv : weight v ≤ 1)
    (F : Frames k K) (a : Fin q → Option (Tag K)) (b : Bool) (i : Instant q)
    {M : Matrix Z (memoryAt ((setup G O hα hα' hβ hO hL).protocol a) D i) ℂ}
    (hm : Bound 1 M) :
    SectorBound (small (monitorCost K α)) (large (monitorCost K α))
      (threshold (monitorCost K α)) (load q k)
      (memory M (physical D v F (setup G O hα hα' hβ hO hL) a b i)) :=
  ((setup_support hα hα' hβ hL G O hO hg hz D v hv F a b i).post hm).sectors

/-- Draft 3, Lemma S5.13. Constants precede the choice of dimension,
budget, matrices, deck, selected slots, frame, time and two directions.
The operator norm of the physical cross block suffices here. -/
theorem sectors {K : ℕ} [NeZero K] {α β : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hβ : 1 ≤ β) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 64 ≤ t₀ ∧
    ∀ {k q : ℕ} [NeZero k] (hL : 1 ≤ load q k)
      (G : Geometry k) (O : Angles k K) (hO : CalibrationCode O α β)
      (z : ℝ), ‖metric G‖ ≤ z → z ≤ c / Real.sqrt (load q k) →
    ∀ {X Y E : Register} (D : Deck (Device k K) X Y E q)
      (v : D.live 0 → ℂ), weight v ≤ 1 →
    ∀ (F : Frames k K) (a : Tag K) (slots : Finset (Fin q))
      (b : Bool) (i : Instant q),
      SectorBound c C t₀ (load q k)
        (physical D v F (setup G O hα hα' hβ hO hL) (restrictTag a slots) b i) := by
  obtain ⟨hc,_,_,hC,_,ht,_⟩ := constants (monitorCost_ge K α)
  refine ⟨_,_,_,hc,hC,ht,?_⟩
  intro k q _ hL G O hO z hg hz X Y E D v hv F a slots b i
  exact (setup_support hα hα' hβ hL G O hO hg hz D v hv F (restrictTag a slots) b i).sectors

/-- Operator form of the lemma, including the Haar representative of
each projected vector and the self-adjoint first-row matrix. -/
theorem spectral_sectors {K : ℕ} [NeZero K] {α β : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hβ : 1 ≤ β) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 64 ≤ t₀ ∧
    ∀ {k q : ℕ} [NeZero k] (hL : 1 ≤ load q k)
      (G : Geometry k) (O : Angles k K) (hO : CalibrationCode O α β)
      (z : ℝ), ‖metric G‖ ≤ z → z ≤ c / Real.sqrt (load q k) →
    ∀ {X Y E : Register} (D : Deck (Device k K) X Y E q)
      (v : D.live 0 → ℂ), weight v ≤ 1 →
    ∀ (F : Frames k K) (a : Tag K) (slots : Finset (Fin q))
      (b : Bool) (i : Instant q),
      SpectralBound c C t₀ (load q k)
        (physical D v F (setup G O hα hα' hβ hO hL) (restrictTag a slots) b i) := by
  obtain ⟨hc,_,_,hC,_,ht,_⟩ := constants (monitorCost_ge K α)
  refine ⟨_,_,_,hc,hC,ht,?_⟩
  intro k q _ hL G O hO z hg hz X Y E D v hv F a slots b i
  exact (setup_support hα hα' hβ hL G O hO hg hz D v hv F (restrictTag a slots) b i).spectral

end QuantumSwitch.Accuracy.Optimal.Sectors
