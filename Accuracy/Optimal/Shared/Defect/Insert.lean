import Accuracy.Optimal.Shared.Defect.Bright
import Accuracy.Optimal.Shared.BPrice.Carry

/-! # Gram matrices of insertions with and without a private test -/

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

theorem insert_pair {X I O : Type} [Fintype X] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {H : Filtration X} {t : ℕ}
    {W : Matrix O I ℂ} (L : H.Site t W) (A D : Matrix O I ℂ) :
    (L.insert A)ᴴ * L.insert D = L.before * (Aᴴ * D) * L.beforeᴴ := by
  change (L.after * A * L.beforeᴴ)ᴴ * (L.after * D * L.beforeᴴ) = _
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L.afterᴴ L.after,L.isoAfter,Matrix.one_mul]

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)
variable (A D : Box k K)

def put (A : Box k K) := (S.staged C a).insertB S.G S.O F s A

theorem put_gram :
    (put S C a s F A)ᴴ * put S C a s F D =
      S.retainB C a F s * (((S.staged C a).second A s)ᴴ *
        (S.staged C a).second D s) * (S.retainB C a F s)ᴴ :=
  insert_pair ((S.law C a F).siteB s) _ _

theorem put_joint (W : CMatrix (Release k)) :
    (put S C a s F A)ᴴ * S.tile C a false s W 1 * put S C a s F D =
      S.retainB C a F s * ((1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
        response S C a s A D W) * (S.retainB C a F s)ᴴ := by
  let L := S.staged C a
  let H := runner S C a s W
  have hc := (L.spectator H S.G S.O F).through s.succ
    (by rw [Fin.val_succ]; unfold atB; omega)
  let G := (S.law C a F).siteB s
  have he : S.tile C a false s W 1 * put S C a s F D =
      G.insert (L.liveControl H s.succ * L.second D s) := by
    rw [signal_end]
    exact G.insert_commute hc.direct (L.second D s)
  rw [Matrix.mul_assoc,he]
  change (G.insert (L.second A s))ᴴ * _ = _
  erw [insert_pair G,← Matrix.mul_assoc (L.second A s)ᴴ]
  have hb : (L.second A s)ᴴ * L.liveControl H s.succ * L.second D s = _ :=
    signal_origin S C a s W A D
  erw [hb]
  rfl

theorem bright_gram (x y z w : Fin k) :
    (S.deltaU C a F c e s (x,y))ᴴ * S.deltaU C a F c e s (z,w) =
      light x z • S.portX C a F e s y w := by
  change (put S C a s F (World.dB (World.U K) F c e (x,y)))ᴴ *
    put S C a s F (World.dB (World.U K) F c e (z,w)) = _
  rw [put_gram,gramB,light_mixed]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

end QuantumSwitch.Accuracy.Optimal.Shared.Defect
