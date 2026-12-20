import Accuracy.Lower.Rare.GateBounds
import Accuracy.Lower.Rare.History
import Accuracy.Lower.FlagWindow.Window

/-!
# Clean positions in the physical code

Each row or column contraction acts on the data register and on the
enabled subspace of the label register. The latter supplies the factor p.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Noise

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Bound)
open QuantumSwitch.Paper.Lower.Environment
open scoped Kronecker Matrix.Norms.L2Operator

variable {k r n : ℕ} (N : Noise k r) (P : Probability) (l : Bit)
    (W : Columns k r) {a : ℝ}

def cleanGate (i : Fin r) : CMatrix (Code k) :=
  gate P l true ((N.η.a : ℂ) • Haar.opBlock W i)

theorem clean_row (h : RowBound (T := .dim k) (Haar.opBlock W) a) :
    RowBound (T := Wire k) (N.cleanGate P l W) (P.p * a) := by
  intro u hu
  unfold cleanGate
  rw [sum_packet, mul_div_assoc]
  have eq : (∑ i, u i • ((N.η.a : ℂ) • Haar.opBlock W i)) =
      (N.η.a : ℂ) • ∑ i, u i • Haar.opBlock W i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [eq]
  have hn := (sq_nonneg _).trans (h u hu)
  exact packet_norm P l (bound_scale _ ((Bound.of_norm _).mono (h u hu))
    (by rw [N.η.a_sq]; exact sub_le_self _ N.η.nonneg) hn) hn

theorem clean_column (h : ColumnBound (T := .dim k) (Haar.opBlock W) a) :
    ColumnBound (T := Wire k) (N.cleanGate P l W) (P.p * a) := by
  unfold ColumnBound cleanGate
  rw [sum_bundle]
  simp only [Matrix.kronecker_smul, ← Finset.smul_sum]
  rw [← Matrix.kronecker_smul]
  have hn := (sq_nonneg _).trans h
  have ht := packet_bound P l (bound_scale N.η.a ((Bound.of_norm _).mono h)
    (by rw [N.η.a_sq]; exact sub_le_self _ N.η.nonneg) hn)
  exact norm_sq_of_bound (ht.permute (exchange _ _) (exchange _ _)) (mul_nonneg P.nonneg hn)

variable [NeZero k] (hw : Wᴴ * W = 1)

theorem clean_record (i : Fin r) :
    (N.branches W hw).kraus P l (N.embedding i) = N.cleanGate P l W i := by
  change gate P l true (N.operation W (N.embedding i)) = _
  rw [N.clean_op]
  rfl

theorem clean_only (e : Emission k) (he : e.1 = clean)
    (hne : (N.branches W hw).kraus P l e ≠ 0) : ∃ i, e = N.embedding i := by
  by_contra h
  apply hne
  have hoff : e ∉ Set.range N.embedding := fun ⟨i,hi⟩ => h ⟨i,hi.symm⟩
  change gate P l (active k e) (N.operation W e) = 0
  rw [N.clean_off W he hoff,gate_tensor]
  simp

end QuantumSwitch.Accuracy.Lower.Rare.Noise
