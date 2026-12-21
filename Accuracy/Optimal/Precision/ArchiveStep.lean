import Accuracy.Optimal.Precision.DuetTape

/-!
# Kraus coordinates with the two release tapes separated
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

open Moments

namespace DoubleTape.Identifies

variable {q : ℕ} {D : DoubleTape k K q} {P : Recording k K q} {d : P.live 0}
    (U : D.Identifies P d)

def archive (t : Fin (q+1)) (h : History k K t.val) (x y : Tape k t.val) (m : D.live t) :=
  P.privateMatrix t d (x,U.live t (y,m)) h

theorem initial (h : History k K 0) (x y : Tape k 0) (m : D.live 0) :
    U.archive 0 h x y m = if m = D.start then 1 else 0 := by
  have hy : y = (fun _ => none) := by funext i; exact Fin.elim0 i
  change (1 : CMatrix (P.live 0)) (U.live 0 (y,m)) d = _
  have he : U.live 0 (y,m) = d ↔ m = D.start := by
    constructor
    · intro h
      exact congrArg Prod.snd ((U.live 0).injective (h.trans U.start.symm))
    · intro h
      subst m
      rw [hy]
      exact U.start
  simp only [Matrix.one_apply,he]

theorem stitch_read (s : Fin q) (i j : Release k) (e : PairEnv k K)
    (y z : Tape k s.val) (m : D.live s.succ) (n : D.live s.castSucc) :
    stitch (P.A s) (P.B s) (i,U.live s.succ (Path.snoc _ s.val (j,y),m))
      (e,U.live s.castSucc (z,n)) =
      if y = z then ∑ u, D.B s (j,m) (e.2,u) * D.A s (i,u) (e.1,n) else 0 := by
  rw [stitch,Matrix.of_apply,← Equiv.sum_comp (U.mid s),Fintype.sum_prod_type]
  simp only [U.readA,U.readB,ite_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases h : y = z <;> simp [h]

theorem successor (s : Fin q) (h : History k K s.val) (e : PairEnv k K)
    (x y : Tape k s.val) (i j : Release k) (m : D.live s.succ) :
    U.archive s.succ (Path.snoc _ _ (e,h)) (Path.snoc _ _ (i,x)) (Path.snoc _ _ (j,y)) m =
      ∑ u, D.B s (j,m) (e.2,u) *
        ∑ n, D.A s (i,u) (e.1,n) * U.archive s.castSucc h x y n := by
  rw [archive,P.privateMatrix_succ,← Equiv.sum_comp (U.live s.castSucc),Fintype.sum_prod_type]
  simp only [Path.last_snoc,U.stitch_read,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Path.drop_snoc x i,Path.drop_snoc h e]
  rfl

end DoubleTape.Identifies

end QuantumSwitch.Accuracy.Optimal.Precision
