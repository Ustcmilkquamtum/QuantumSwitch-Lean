import Accuracy.Optimal.Shared.Sites
import Accuracy.Optimal.Shared.MarkedWick
import Accuracy.Optimal.Shared.CollectiveLaplace

/-! # First moments of the collective symbol -/

open Equiv Matrix MeasureTheory QIT
open scoped ComplexConjugate ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def pairWord (a u : Words n T) : Words n (T × T) := fun s => (a s,u s)

def markedEntry (i j : T) (u v : Words n T) (x : T × T → ℂ) : ℂ :=
  collectiveK x j i * wordPower n (collectiveK x) u v

omit [DecidableEq T] in
theorem markedEntry_expand (i j : T) (u v : Words n T) (x : T × T → ℂ) :
    markedEntry i j u v x =
      ∑ a : Words n T, ∑ b : T, wordMonomial
        (Fin.cons (b,j) (pairWord a u)) (Fin.cons (b,i) (pairWord a v)) x := by
  rw [markedEntry,collectiveK_entry,rawGram_entry,Finset.mul_sum]
  simp_rw [Finset.sum_mul,wordMonomial_cons]
  rfl

omit [DecidableEq T] in
theorem markedEntry_int (i j : T) (u v : Words n T) :
    Integrable (markedEntry i j u v) (standard (T × T)) := by
  rw [show markedEntry i j u v = _ from funext (markedEntry_expand i j u v)]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    word_integrable' (Fin.cons (b,j) (pairWord a u)) (Fin.cons (b,i) (pairWord a v))

omit [DecidableEq T] in
theorem collectiveB_entry (u v : Words n T) :
    collectiveB T n u v = ∑ a : Words n T, meanWord (pairWord a u) (pairWord a v) := by
  rw [collectiveB,meanMat_apply]
  simp_rw [rawGram_entry]
  exact integral_finsetSum _ fun a _ => word_integrable' (pairWord a u) (pairWord a v)

theorem markedEntry_step (i j : T) (u v a : Words n T) :
    (∑ b : T, meanWord (Fin.cons (b,j) (pairWord a u)) (Fin.cons (b,i) (pairWord a v))) =
      (Fintype.card T : ℂ) * delta j i * meanWord (pairWord a u) (pairWord a v) +
        ∑ s, delta j (v s) * meanWord (pairWord a u) (pairWord a (Function.update v s i)) := by
  simp_rw [marked_wick]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [delta]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hh : Function.update (pairWord a v) s (a s,i) = pairWord a (Function.update v s i) := by
    funext t
    by_cases ht : t = s
    · simp [ht,pairWord]
    · simp [ht,pairWord]
  simp only [show pairWord a v s = (a s,v s) from rfl,delta,Prod.mk.injEq,ite_and,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hh]

theorem markedEntry_integral (i j : T) (u v : Words n T) :
    (∫ x, markedEntry i j u v x ∂standard (T × T)) =
        (Fintype.card T : ℂ) * delta j i * collectiveB T n u v +
          ∑ s, delta j (v s) * collectiveB T n u (Function.update v s i) := by
  have hi (a : Words n T) (b : T) : Integrable (wordMonomial
      (Fin.cons (b,j) (pairWord a u)) (Fin.cons (b,i) (pairWord a v))) (standard (T × T)) :=
    word_integrable' (Fin.cons (b,j) (pairWord a u))
      (Fin.cons (b,i) (pairWord a v))
  simp_rw [markedEntry_expand]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b]
  change (∑ a : Words n T, ∑ b : T, meanWord (Fin.cons (b,j) (pairWord a u))
    (Fin.cons (b,i) (pairWord a v))) = _
  simp_rw [markedEntry_step,collectiveB_entry]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

omit [DecidableEq T] in
theorem rawMarked_int (i j : T) (n : ℕ) :
    intMat (standard (T × T)) (fun x => collectiveK x j i • wordPower n (collectiveK x)) :=
  fun u v => markedEntry_int i j u v

theorem rawMarked_mean (i j : T) (n : ℕ) :
    meanMat (standard (T × T)) (fun x => collectiveK x j i • wordPower n (collectiveK x)) =
      ((Fintype.card T : ℂ) * delta j i) • collectiveB T n +
      collectiveB T n * collectiveOp n (Matrix.single i j 1) := by
  ext u v
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,collectiveOp,Matrix.mul_sum,Matrix.sum_apply]
  simp_rw [atSite_mul_entry]
  exact markedEntry_integral i j u v

theorem collectiveMarked (i j : T) (n : ℕ) (x : T × T → ℂ) :
    collectiveK x j i • collectiveEffect n x =
      invRoot (collectiveB T n) * (collectiveK x j i • wordPower n (collectiveK x)) *
      invRoot (collectiveB T n) := by
  rw [collectiveEffect,collectiveIso_gram,Matrix.mul_smul,Matrix.smul_mul]

theorem collectiveFirst_int (i j : T) (n : ℕ) :
    intMat (standard (T × T)) (fun x => collectiveK x j i • collectiveEffect n x) := by
  simp_rw [collectiveMarked]
  exact ((rawMarked_int i j n).left _).right _

theorem collectiveFirst (i j : T) (n : ℕ) :
    meanMat (standard (T × T)) (fun x => collectiveK x j i • collectiveEffect n x) =
      ((Fintype.card T : ℂ) * delta j i) • (1 : CMatrix (Words n T)) +
        collectiveOp n (Matrix.single i j 1) := by
  let H : CMatrix T := Matrix.single i j 1
  have hc := invRoot_commute (collectiveB_posDef T n).isUnit (collectiveB_op n H)
  simp_rw [collectiveMarked]
  rw [meanMat_right ((rawMarked_int i j n).left _),meanMat_left (rawMarked_int i j n),
    rawMarked_mean,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    invRoot_normalize (collectiveB_posDef T n),← Matrix.mul_assoc,Matrix.mul_assoc _ (collectiveOp n H),
    ← hc.eq,← Matrix.mul_assoc,invRoot_normalize (collectiveB_posDef T n),Matrix.one_mul]

end QuantumSwitch.Accuracy.Optimal.Shared
