import Accuracy.Optimal.Sectors.Result
import Verification.Audit

/-! # Draft 3, Lemma S5.13 with all six observables and both Haar frames -/

open QIT Matrix QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Precision Optimal.Sectors Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

example {K : ℕ} [NeZero K] {α β : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1/2) (hβ : 1 ≤ β) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 64 ≤ t₀ ∧
    ∀ {k q : ℕ} [NeZero k] (hL : 1 ≤ load q k)
      (G : Geometry k) (O : Angles k K) (hO : Shared.CalibrationCode O α β)
      (z : ℝ), ‖metric G‖ ≤ z → z ≤ c / Real.sqrt (load q k) →
    ∀ {X Y E : Register} (D : Deck (Device k K) X Y E q)
      (v : D.live 0 → ℂ), weight v ≤ 1 →
    ∀ (F : Frames k K) (a : Tag K) (slots : Finset (Fin q))
      (b : Bool) (cutoff : Instant q),
      let S := Sectors.setup G O hα hα' hβ hO hL
      let tags := restrictTag a slots
      let Z := memoryAt (S.protocol tags) D cutoff
      let f := physical D v F S tags b cutoff
      ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k cutoff.sites Z),
        Tracks a f v ∧ sizeField f = weight v ∧ weight v ≤ 1 ∧
        ∀ u : Axes k,
          (∀ p, (Sectors.measure u L cutoff.sites Z p).IsHermitian) ∧
          (∀ p r, Commute (Sectors.measure u L cutoff.sites Z p) (Sectors.measure u L cutoff.sites Z r)) ∧
          (∀ p r x y, Commute (high (Sectors.measure u L cutoff.sites Z p) x) (high (Sectors.measure u L cutoff.sites Z r) y)) ∧
          (∀ p x, 0 ≤ x → ∃ g : FrameFn k cutoff.sites Z,
            Tracks a g (high (Sectors.measure u L cutoff.sites Z p) x *ᵥ v) ∧
            sizeField g = weight (high (Sectors.measure u L cutoff.sites Z p) x *ᵥ v)) ∧
          energy (cfc (fun x : ℝ => Real.exp (c*x)) (Sectors.measure u L cutoff.sites Z .count)) v ≤
            Real.exp (C*(k*(load q k))) ∧
          ∀ t : ℝ, t₀ ≤ t →
            weight (high (Sectors.measure u L cutoff.sites Z .row) (t*k*(load q k)) *ᵥ v) ≤ C*Real.exp (-c*t*k*(load q k)) ∧
            ∀ (s : Bool) (i j : Bit) (hne : i ≠ j),
              let r := t*(if s then (k:ℝ)^3*(load q k) else (k:ℝ)^2*(load q k))
              weight (high (Sectors.measure u L cutoff.sites Z (.block s i j hne)) r *ᵥ v) +
              weight (high (Sectors.measure u L cutoff.sites Z (.block s j i hne.symm)) r *ᵥ v) ≤ (C/t)^k :=
  Sectors.spectral_sectors hα hα' hβ

example {k K q R : ℕ} [NeZero k] [NeZero K] {X Y E : Register}
    (D : Deck (Device k K) X Y E q) (v : D.live 0 → ℂ) (F : Frames k K)
    (S : Setting k K q R) (a : Fin q → Option (Tag K)) {A : ℝ}
    (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (hb : Fintype.card (Key K) * (6 * (R : ℝ)) ≤ A*k*load q k)
    (hz : ‖metric S.G‖ ≤ 1/Real.sqrt (load q k)) (b : Bool) (i : Instant q) :
    SectorBound (Sectors.small A) (Sectors.large A) (Sectors.threshold A) (load q k)
      (physical D v F S a b i) :=
  physical_sectors D v F S a ha hT hv hb hz b i

run_cmd do
  for n in [``Sectors.high_project,``Sectors.high_tail,``Sectors.square_positive,
    ``Sectors.square_reverse,``Sectors.square_column,``Sectors.square_tower,
    ``Sectors.orientation_commutes,``Sectors.cross_commutes,``Sectors.square_cost,
    ``Sectors.power_cost,``Sectors.quadratic_moment,``Sectors.quadratic_both,
    ``Sectors.count_piece,``Sectors.count_exp,``Sectors.number_mean,
    ``Sectors.row_project,``Sectors.row_mean,``Sectors.row_estimate,
    ``Sectors.project_orthogonal,``Sectors.commute,``Sectors.shape_total,
    ``Sectors.firstRow_sector,``Sectors.high_firstRow,``Sectors.measure_self,
    ``Sectors.measure_commute,``Sectors.high_pair,``Sectors.root_project,
    ``Sectors.project_tracks,``Sectors.letter_tracks,``Sectors.square_tracks,
    ``Sectors.number_tracks,``Sectors.number_mgf,``Sectors.high_size,
    ``Sectors.Calibrated.ready,``Sectors.Calibrated.sectors,``Sectors.slot_rank_one,
    ``Sectors.Incident.input_test,``Sectors.Incident.calibrated,``Sectors.pair_controlled,
    ``Sectors.pair_sectors_A,``Sectors.Second.box_basis,``Sectors.Second.core_trace,
    ``Sectors.Second.mass_probe,``Sectors.Second.box_test,``Sectors.Second.box_ray,
    ``Sectors.pair_le,``Sectors.Second.beam_basis,``Sectors.Second.beam_poly,
    ``Sectors.calibrated_B,``Sectors.pair_sectors_B,``Sectors.pair_next,
    ``Sectors.between_A,``Sectors.between_B,``Sectors.monitor_bound,
    ``Sectors.picks_restrict,``Sectors.physical_sectors,``Sectors.after_memory,
    ``Sectors.Supports.spectral,``Sectors.sectors,``Sectors.spectral_sectors] do
    Verification.checkTheorem n
