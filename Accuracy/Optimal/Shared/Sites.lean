import Accuracy.Optimal.Shared.Collective

/-! # Collective one-site actions on tensor words -/

open Equiv Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young Gaussian

variable {n : ℕ} {T : Type} [DecidableEq T]

def atSite (s : Fin n) (A : CMatrix T) : CMatrix (Words n T) :=
  Words.tensor (fun t => if t = s then A else 1)

def collectiveOp (n : ℕ) (A : CMatrix T) : CMatrix (Words n T) :=
  ∑ s : Fin n, atSite s A

theorem atSite_entry (s : Fin n) (A : CMatrix T) (u v : Words n T) :
    atSite s A u v =
      A (u s) (v s) * (if ∀ t, t ≠ s → u t = v t then 1 else 0) := by
  rw [atSite,Words.tensor_entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ s),ite_eq_left rfl]
  congr 1
  have h : ∀ t ∈ Finset.univ.erase s, (if t = s then A else 1) (u t) (v t) =
      if u t = v t then 1 else 0 := by
    intro t ht
    rw [ite_eq_right (Finset.mem_erase.mp ht).1,Matrix.one_apply]
  rw [Finset.prod_congr rfl h,Finset.prod_boole]
  simp

theorem atSite_single (s : Fin n) (i j : T) (u v : Words n T) :
    atSite s (Matrix.single i j 1) u v =
      if u = Function.update v s i then delta j (v s) else 0 := by
  have he : u = Function.update v s i ↔ u s = i ∧ ∀ t, t ≠ s → u t = v t := by
    constructor
    · rintro rfl
      exact ⟨Function.update_self _ _ _,fun _ h => Function.update_of_ne h _ _⟩
    rintro ⟨h,hh⟩
    funext t
    by_cases ht : t = s
    · simp [ht,h]
    · rw [Function.update_of_ne ht,hh t ht]
  simp only [atSite_entry,he,Matrix.single_apply,delta]
  by_cases hi : u s = i <;> by_cases hj : v s = j <;>
    simp [hi,hj,eq_comm (a := j),eq_comm (a := i)]

variable [Fintype T]

theorem atSite_mul_entry (B : CMatrix (Words n T)) (s : Fin n) (i j : T) (u v : Words n T) :
    (B * atSite s (Matrix.single i j 1)) u v =
      delta j (v s) * B u (Function.update v s i) := by
  simp [Matrix.mul_apply,atSite_single,mul_ite,mul_comm]

theorem wires_site (g : Perm (Fin n)) (s : Fin n) (A : CMatrix T) :
    wires T n g * atSite s A = atSite (g s) A * wires T n g := by
  have he : wires T n g * atSite s A * (wires T n g)ᴴ = atSite (g s) A := by
    refine (Yoshida.perm_conj g _).trans ?_
    ext u v
    change (∏ t : Fin n, (if t = s then A else 1) (u (g t)) (v (g t))) = _
    rw [atSite,Words.tensor_entry]
    exact Fintype.prod_equiv g _ _ fun t => by simp
  have hh := congrArg (fun M => M * wires T n g) he
  rw [Matrix.mul_assoc _ (wires T n g)ᴴ,(wires_unitary T n) g,← map_mul,inv_mul_cancel,
    map_one,Matrix.mul_one] at hh
  exact hh

theorem wires_collective (g : Perm (Fin n)) (A : CMatrix T) :
    Commute (wires T n g) (collectiveOp n A) := by
  unfold Commute SemiconjBy collectiveOp
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact Fintype.sum_equiv g _ _ (fun s => wires_site g s A)

theorem collectiveB_op (n : ℕ) (A : CMatrix T) :
    Commute (collectiveB T n) (collectiveOp n A) := by
  unfold Commute SemiconjBy
  rw [collectiveB_wick,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,(wires_collective σ⁻¹ A).eq]

end QuantumSwitch.Accuracy.Optimal.Shared
