import Paper.Lower.Estimate.Average
import Paper.Lower.Estimate.Tails

/-!
# One deterministic plan suffices for every Haar draw and every mask
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {T : Register} [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {q n j M N : ℕ} {ε η τ Ctail : ℝ} (L : Plan T R q n) (C : SwitchCircuit T M N)

namespace Plan

def Realizes : Prop :=
  ∀ W V : Channel T T, L.c.run (fun i => if i ∈ L.A then W.map else V.map) =
    (C.output W V).map

omit [Fintype R] [DecidableEq R] [Nonempty R] in
theorem exists_plan (ρ : R ↪ T × T) (hq : M + N ≤ q) :
    ∃ L : Plan T R q (2*q), L.Realizes C := by
  obtain ⟨c,A,B,hd,hc,ha,hb,h⟩ := Flags.schedule C hq
  exact ⟨⟨c,ρ,A,B,hd,hc,ha.le,hb.le⟩,h⟩

theorem signal_lower (hC : L.Realizes C) (hs : C.Simulates ε)
    (h : Admissible ε η τ Ctail (Fintype.card T) (Fintype.card R) q j)
    (W V : StiefelArray T R) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    (1-η)^2 * cross W V - (1-(1-η)^2+2*ε) * (orderMass W V / 2) ≤
      avg η (fun s => L.signal s W V) := by
  have hl := Flags.lower C hs h.epsilon W V hw hv η h.noise_pos.le h.noise_le
  rw [← hC,observed L.c L.ρ L.A L.B (probe T) W V L.cover hw hv η h.noise_pos.le h.noise_le]
    at hl
  unfold signal
  rw [avg_mul]
  exact hl

theorem trial (ι : T ↪ T × R) (hC : L.Realizes C) (hs : C.Simulates ε)
    (h : Admissible ε η τ Ctail (Fintype.card T) (Fintype.card R) q j)
    (X : Pairs (T × R)) :
    let W := cols ι X.1
    let V := cols ι X.2
    (1-η)^2 * cross W V - (1-(1-η)^2+2*ε) * (orderMass W V / 2) ≤
      35 * ((j : ℝ) / Fintype.card R + τ) * (orderMass W V + L.residual η W V) +
      τ⁻¹ * L.residual η W V + 32 * τ⁻¹ * reverseCost η (Fintype.card T) q +
      32 * (1 + (q : ℝ) / Fintype.card R)^2 * (q : ℝ)^2 * penalty (bad ι Ctail) j X := by
  have hw := Haar.cols_iso ι X.1
  have hv := Haar.cols_iso ι X.2
  have ht := pair_tail ι Ctail h.width X
  exact (L.signal_lower C hC hs h _ _ hw hv).trans (L.avg_signal _ _ hw hv h ht.1 ht.2)

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
