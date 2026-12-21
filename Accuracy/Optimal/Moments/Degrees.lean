import Accuracy.Optimal.Moments.Tape
import Accuracy.Optimal.Shared.Sites
import QuantumSwitch.Haar.Model
import QuantumSwitch.Haar.Monomials

/-!
# Column generators on the finite space of frame polynomials

The scalar degree identity gives exact orthogonality of distinct
degrees without any lower bound on the size of the frame.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Haar Shared
open scoped ComplexConjugate

variable {T : Type} [Fintype T] [DecidableEq T] {n m : ℕ}

theorem total_R (a b : Words n T) :
    ∑ i : T, R i i (mon a b) = (n : ℂ) • mon a b := by
  simp only [R_mon]
  rw [Finset.sum_comm]
  simp [Function.update_eq_self,Algebra.smul_def]

variable [Nonempty T]

def cell (a b : Words n T) (V : Haar.Frame T) : ℂ :=
  power n V.val a b

theorem cell_eval (a b : Words n T) (V : Haar.Frame T) :
    cell a b V = (Haar.full (Function.Embedding.refl T)).eval V (mon a b) := by
  change _ = value (cols (Function.Embedding.refl T) V) (mon a b)
  simp only [cell, power, Words.tensor_entry,mon,map_prod,value_X]
  rfl

theorem cell_regular (a b : Words n T) : Regular (cell a b) := by
  rw [show cell a b = _ from funext (cell_eval a b)]
  exact (Haar.full (Function.Embedding.refl T)).regular _

theorem cell_diff (a b : Words n T) (i j : T) (V : Haar.Frame T) :
    Haar.D i j (cell a b) V =
      ∑ r : Fin n, if j = b r then cell a (Function.update b r i) V else 0 := by
  let M := Haar.full (Function.Embedding.refl T)
  have h := congrFun (M.derivative i j (mon a b)) V
  change Haar.D i j (fun W => M.eval W (mon a b)) V = _ at h
  rw [show cell a b = _ from funext (cell_eval a b)]
  simpa only [R_mon,map_sum,apply_ite (M.eval V),map_zero,cell_eval] using h

theorem cell_collective (a b : Words n T) (i j : T) (V : Haar.Frame T) :
    Haar.D i j (cell a b) V =
      (power n V.val * collectiveOp n (Matrix.single i j 1)) a b := by
  rw [cell_diff,collectiveOp,Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Matrix.mul_apply,atSite_single,Gaussian.delta,cell,mul_ite]

theorem cell_orthogonal (a b : Words n T) (c d : Words m T) (hne : n ≠ m) :
    pairing (cell a b) (cell c d) = 0 := by
  let M := Haar.full (Function.Embedding.refl T)
  have e : (m:ℂ) * M.ip (mon a b) (mon c d) =
      (n:ℂ) * M.ip (mon a b) (mon c d) := by
    calc
      _ = M.ip (mon a b) (∑ i : T, R i i (mon c d)) := by rw [total_R,M.ip_smul]
      _ = ∑ i, M.ip (R i i (mon a b)) (mon c d) := by
        rw [M.ip_sum]
        exact Finset.sum_congr rfl fun i _ => M.ip_R _ _ i i
      _ = conj (M.ip (mon c d) (∑ i : T, R i i (mon a b))) := by
        rw [M.ip_sum,map_sum]
        exact Finset.sum_congr rfl fun i _ => (M.ip_star _ _).symm
      _ = _ := by rw [total_R,M.ip_smul,map_mul,map_natCast,M.ip_star]
  have hmn : (m:ℂ) ≠ n := by exact_mod_cast Ne.symm hne
  rw [show cell a b = _ from funext (cell_eval a b),
    show cell c d = _ from funext (cell_eval c d)]
  exact (mul_eq_mul_right_iff.mp e).resolve_left hmn

end QuantumSwitch.Accuracy.Optimal.Moments
