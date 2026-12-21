import Accuracy.Optimal.Shared.Defect.Insert
import Accuracy.Optimal.Shared.Defect.Flash
import Accuracy.Optimal.Shared.BPrice.Marginals

/-! # The exact double pullback on the unnormalised Bell table -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Defect
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open BPrice

open Transcript PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)
variable (i j r y z : Fin k)

def charge := (tariff k : ℂ) * ((S.activeY C a s n) j j * (S.activeY C a s n) r r)

def wire (y z : Fin k) :=
  ((S.staged C a).deck.gate s).relay (resetLaw (inject K 1 e (columnUnit (y,z))))

def localPair :=
  response S C a s (World.dB (World.B K) F c e (i,j)) (World.dB (World.B K) F c e (i,r))
    (stripCell e e (columnUnit (y,z)) (columnUnit (j,r)))

theorem local_identity :
    localPair S C a c e s F i j r y z =
      ∑ n, charge S C a s n j r •
        (wire S C a e s y z ⊗ₖ Matrix.single n n (1:ℂ)) := by
  ext ⟨u,m⟩ ⟨v,h⟩
  unfold localPair
  erw [record_response,dark_mixed,map_smul,filter_entry,Matrix.sum_apply,
    Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp [wire,charge,Matrix.single_apply,mul_ite]
  · intro n _ hn
    simp [hn]

theorem wire_lift :
    S.retainB C a F s * ((1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
      (wire S C a e s y z ⊗ₖ Matrix.single n n (1:ℂ))) * (S.retainB C a F s)ᴴ =
      V S C a e s F n y z := rfl

theorem dark_gram :
    (S.deltaB C a F c e s (i,j))ᴴ * tab S C a e s (y,j) (z,r) *
      S.deltaB C a F c e s (i,r) =
      ∑ n, charge S C a s n j r • V S C a e s F n y z := by
  change (put S C a s F (World.dB (World.B K) F c e (i,j)))ᴴ *
    S.tile C a false s (stripCell e e (columnUnit (y,z)) (columnUnit (j,r))) 1 *
    put S C a s F (World.dB (World.B K) F c e (i,r)) = _
  rw [put_joint]
  change S.retainB C a F s * ((1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
    localPair S C a c e s F i j r y z) * (S.retainB C a F s)ᴴ = _
  rw [local_identity,tensor_sum,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

def total : ℝ := tariff k * ((S.activeY C a s n).trace.re)^2

theorem charge_total :
    (∑ j, ∑ r, charge S C a s n j r) = (total S C a s n : ℂ) := by
  unfold charge total
  simp only [← Finset.mul_sum,← Finset.sum_mul,Complex.ofReal_mul,
    real_trace (Q_proj S C a s n),sq]
  rfl

theorem total_le : total S C a s n ≤ k/6 := by
  let Q := S.activeY C a s n
  have hp := Q_proj S C a s n
  have hn : 0 ≤ Q.trace.re := le_trans (by positivity) (Q_large S C a s n)
  have hu : Q.trace.re ≤ k := by
    have hx := proj_trace hp.one_sub
    rw [Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,Complex.sub_re,
      Complex.natCast_re] at hx
    apply sub_nonneg.mp
    rw [hx]
    exact Nat.cast_nonneg _
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  unfold total tariff
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ hn hu 2).trans_eq (by ring)

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
