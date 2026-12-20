import Accuracy.Lower.Rare.ReplacementBound
import Accuracy.Lower.Rare.Truncated
import QuantumSwitch.Haar.Product

/-!
# A pair of isometries inserted throughout one fixed schedule
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Base)

variable {k r n : ℕ}

def side (D : Positions n) (s : Fin n) : Bit := if s ∈ D then 0 else 1
def sites (D : Positions n) (l : Bit) : Positions n := if l = 0 then D else Dᶜ

theorem mem_sites {D : Positions n} {s : Fin n} {l : Bit} :
    s ∈ sites D l ↔ side D s = l := by
  fin_cases l <;> by_cases h : s ∈ D <;> simp [sites,side,h]

structure Experiment (k r n : ℕ) where
  D : Positions n
  P : Probability
  N : Noise k r
  W : Columns k r
  V : Columns k r
  hw : Wᴴ * W = 1
  hv : Vᴴ * V = 1

abbrev Sample (k r : ℕ) := Haar.Pairs (Fin k × Fin r)
abbrev ColumnMap (k r : ℕ) := Fin k ↪ Fin k × Fin r

def sample (D : Positions n) (P : Probability) (N : Noise k r)
    (ι : ColumnMap k r) (U : Sample k r) : Experiment k r n where
  D := D
  P := P
  N := N
  W := Haar.cols ι U.1
  V := Haar.cols ι U.2
  hw := Haar.cols_iso ι U.1
  hv := Haar.cols_iso ι U.2

namespace Experiment

variable (G : Experiment k r n)

def data (l : Bit) : Columns k r := if l = 0 then G.W else G.V

theorem data_iso (l : Bit) : (G.data l)ᴴ * G.data l = 1 := by
  unfold data
  split
  · exact G.hw
  · exact G.hv

variable [NeZero k]

def channel (l : Bit) : Branches k (Emission k) :=
  G.N.branches (G.data l) (G.data_iso l)

def run : Base (Wire k) (Emission k) n := base G.D G.P (G.channel 0) (G.channel 1)

def actual (C : Protocol k n) := physical C G.run.family

def target := ideal (G.channel 0) (G.channel 1) G.P

def output (C : Protocol k n) (b : Bit) := selected (G.actual C) b

def kept (C : Protocol k n) (m : ℕ) (b : Bit) := trim C m (G.output C b)

def state (C : Protocol k n) (b : Bit) := trajectory C G.run.family b both

theorem family {s : Fin n} {l : Bit} (h : s ∈ sites G.D l) :
    G.run.family s = (G.channel l).kraus G.P l := by
  rw [← mem_sites.mp h]
  change filling _ _ _ _ s = _
  unfold filling side
  split <;> rfl

theorem close {ε : ℝ} {C : Protocol k n} (h : Simulates C G.D ε) :
    Close (G.actual C) G.target ε := h G.P (G.channel 0) (G.channel 1)

theorem keep_error (C : Protocol k n) {m : ℕ}
    (hm : 0 < m) (hn : 16*n*G.P.p ≤ m) (b : Bit) :
    weight (G.output C b - G.kept C m b) ≤ ((4 : ℝ)⁻¹)^m :=
  trim_error C G.D G.P (A := G.channel 0) (B := G.channel 1) rfl rfl hm hn b

theorem output_le {ε : ℝ} {C : Protocol k n} (h : Simulates C G.D ε)
    (he : ε ≤ G.P.p^4) (b : Bit) : weight (G.output C b) ≤ 2 * G.P.p^2 :=
  selected_norm (G.close h) he b

theorem kept_le {ε : ℝ} {C : Protocol k n} (h : Simulates C G.D ε)
    (he : ε ≤ G.P.p^4) (m : ℕ) (b : Bit) : weight (G.kept C m b) ≤ 2 * G.P.p^2 :=
  (trim_bound C m (G.output C b)).trans (G.output_le h he b)

theorem state_mem (C : Protocol k n) (b : Bit) :
    G.state C b ∈ Frame.sector C (Fin k) (G.run.before 0) :=
  trajectory_mem C G.run b both

theorem state_weight (C : Protocol k n) (b : Bit) : weight (G.state C b) = 1 :=
  trajectory_weight C G.run b both

theorem read_state (C : Protocol k n) (b : Bit) :
    read C (b,both,both) (G.state C b) = G.output C b :=
  read_trajectory C G.run.family b both _

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
