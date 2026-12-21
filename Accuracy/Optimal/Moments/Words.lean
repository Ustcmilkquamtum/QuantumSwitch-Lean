import Accuracy.Optimal.Moments.Column
import QuantumSwitch.Gaussian.BlockWords
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Ordered products and a single random linear combination -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Column
open Matrix QIT Lower Lower.Frame

variable {I X : Type} [Fintype X] [DecidableEq X] (A : I → CMatrix X) {n : ℕ}

def word (f : Fin n → I) : CMatrix X := (List.ofFn fun t => A (f t)).prod

theorem word_cons (i : I) (f : Fin n → I) :
    word A (Fin.cons i f) = A i * word A f := by
  simp only [word,List.ofFn_succ,List.prod_cons,Fin.cons_zero,Fin.cons_succ]

theorem word_permute (hc : ∀ i j, Commute (A i) (A j))
    (f : Fin n → I) (σ : Equiv.Perm (Fin n)) :
    word A (f ∘ σ) = word A f := by
  refine (σ.ofFn_comp_perm (fun t => A (f t))).prod_eq' ?_
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  exact hc _ _

theorem word_commute (hc : ∀ i j, Commute (A i) (A j))
    (f : Fin n → I) (i : I) : Commute (A i) (word A f) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,List.ofFn_succ,List.prod_cons]
    exact (hc _ _).mul_right (ih fun t => f t.succ)

theorem word_smul (z : I → ℂ) (f : Fin n → I) :
    word (fun i => z i • A i) f = (∏ t, z (f t)) • word A f := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,word,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,
      Fin.prod_univ_succ]
    change _ * word (fun i => z i • A i) (fun t : Fin n => f t.succ) = _
    rw [ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl

variable [Fintype I]
def random (z : I → ℂ) : CMatrix X := ∑ i, z i • A i

theorem random_pow (z : I → ℂ) (n : ℕ) :
    random A z ^ n = ∑ f : Fin n → I, (∏ t, z (f t)) • word A f := by
  rw [random,Gaussian.word_pow_sum]
  exact Finset.sum_congr rfl fun f _ => word_smul A z f

theorem mass_words (hc : ∀ i j, Commute (A i) (A j)) (n : ℕ) (v : X → ℂ) :
    mass A n v = ∑ f : Fin n → I, weight (word A f *ᵥ v) := by
  classical
  induction n generalizing v with
  | zero => simp [word]
  | succ n ih =>
    rw [mass_succ,← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,word_cons,(word_commute A hc f i).eq,
      Matrix.mulVec_mulVec]

end QuantumSwitch.Accuracy.Optimal.Moments.Column
