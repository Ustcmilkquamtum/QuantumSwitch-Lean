import Accuracy.Optimal.Precision.Program.Cost

/-! # Agreement of the preceding X information with the actual mid history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem untouched [NeZero k] (D : Bank k K) (g : Bit) (t : Setting.TicketA D R) :
    Setting.nextA D t (bx K g) = D (bx K g) := by
  rcases t with _|⟨a,_|⟨r,c,o⟩⟩
  · rfl
  · rfl
  · exact D.change_elsewhere _ o (by simp [aKey,bx])

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

abbrev memory (m : (S.staged C a).tapes.mid s) := (S.beforeA a s).mid s m

def raw (m : (S.staged C a).tapes.mid s) (g : Bit) :=
  (memory S C a s m (bx K g)).alive

def cut (m : (S.staged C a).tapes.mid s) (g : Bit) :=
  (memory S C a s m).Px (angle a g)

theorem prior_now (m : (S.staged C a).tapes.mid s) :
    memory S C a s m = (S.opened (Setting.select q a) s.castSucc).epoch.bank m.1.1.2 := by
  change S.earlierMid (Setting.select q a) (atA s) s
    (S.earlier (Setting.select q a) (atA s) s.castSucc) m.1 = _
  rw [Setting.earlierMid,ite_eq_left le_rfl]
  exact S.earlier_now _ s.castSucc _

theorem raw_now (m : (S.staged C a).tapes.mid s) (g : Bit) :
    ((S.openedMid (Setting.select q a) s).epoch.bank m.1 (bx K g)).alive = raw S C a s m g := by
  rw [raw,prior_now]
  exact congrArg Pool.alive (untouched _ g m.1.2.1)

theorem raw_trace (m : (S.staged C a).tapes.mid s) (g : Bit) :
    (raw S C a s m g).D.trace.re ≤ k := by
  rw [← raw_now]
  let W := S.openedMid (Setting.select q a) s
  let P := W.epoch.bank m.1 (bx K g)
  have hp : P.alive.count * R ≤ q :=
    Survivor.count_le P ((W.allowed s.isLt s.isLt.le m.1).2 (some g))
  have ht : (P.alive.count : ℝ) * R ≤ q := by exact_mod_cast hp
  refine P.alive.total.trans ?_
  apply le_of_mul_le_mul_right _ (by exact_mod_cast S.positive : (0 : ℝ) < R)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right S.small (Nat.cast_nonneg (α:=ℝ) k)) (Nat.cast_nonneg R)
  linarith [S.budget,Nat.cast_nonneg (α:=ℝ) q]

theorem raw_cut (m : (S.staged C a).tapes.mid s) (g : Bit) :
    (raw S C a s m g).Qᵀ * cut S C a s m g = cut S C a s m g :=
  (memory S C a s m).Px_b _ g

theorem cut_proj (m : (S.staged C a).tapes.mid s) (g : Bit) :
    IsStarProjection (cut S C a s m g) :=
  ((memory S C a s m).allX _).projection


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
