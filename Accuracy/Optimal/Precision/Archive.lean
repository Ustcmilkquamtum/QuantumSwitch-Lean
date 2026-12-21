import Accuracy.Optimal.Precision.PairedIndex

/-!
# The calibrated operator identity on the complete physical history
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open Moments Recording

variable {q R : ℕ}

namespace Recording

variable (P : Recording k K q) (d : P.live 0)

def witness (W : CMatrix (Tape k q)) :=
  Iso.back (P.write d) (W ⊗ₖ (1 : CMatrix P.End))

theorem witness_apply (U : Probes k q) (h g : Fin (2*q) → Env k K) :
    P.witness d (kernel U) h g =
      P.inspect (Fin.last q) U 1 (pairs _ _ h) (pairs _ _ g) d d := by
  simp only [witness,Iso.back,write,inspect,sectionAt,Pipe.slice,Iso.perm,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Equiv.refl_apply,
    privateMatrix]
  rfl

end Recording

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)

abbrev campaign (a : Tag K) := S.protocol (select q a)

abbrev start (a : Tag K) := S.init (select q a)

theorem witness_expect (a : Tag K) (U : Probes k q) (h g : Fin (2*q) → Env k K) :
    (S.campaign a).witness (S.start a) (kernel U) h g =
      S.expect (select q a) (Fin.last q) U (fun _ => 1) (pairs _ _ h) (pairs _ _ g) := by
  rw [witness_apply,expect,Window.memory,Epoch.value_one]
  rfl

theorem aggregate (s : Fin q) (p r : Pair k) :
    ∑ a : Tag K, (S.campaign a).witness (S.start a) (kernel (S.marked s p r a)) =
      (K:ℂ)^2 • kernel (lone (timeA s) (adjust S.G p r)) := by
  ext h g
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,witness_expect]
  rw [S.sum_mark,cut_last,cut_last,cut_last,kernel_pair_lone]
  rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
