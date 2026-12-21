import Accuracy.Optimal.Moderate.Uniform

/-! # A partial trace assertion stable under operations on the first coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Young Shared Equiv Function

variable {n k : ℕ} {G : Type}

variable {A B : Type}

def entry (u : Table n k (A × G)) (x : Pairs n k) (a : A) : G → ℂ := fun z => u (x,a,z)

variable [Fintype G] {u : Table n k (A × G)} {t : Fin n}

def TraceLaw (t : Fin n) (u : Table n k (A × G)) : Prop :=
  ∀ x y : Pairs n k, ∀ a b : A, ∀ l m i j z : Fin k,
    overlap (entry u (update x t (l,i)) a) (entry u (update y t (m,j)) b) =
      if i = j then
        overlap (entry u (update x t (l,z)) a) (entry u (update y t (m,z)) b)
      else 0

theorem TraceLaw.global [Fintype A] (hu : TraceLaw t u) : UniformAt t u where
  orthogonal x y h := by
    change ∑ j : A × G, conj (u (x,j)) * u (y,j) = 0
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero (fun a _ => by
      have hs := hu x y a a (x t).1 (y t).1 (x t).2 (y t).2 (x t).2
      rw [ite_eq_right h,Prod.mk.eta,Prod.mk.eta,update_eq_self,update_eq_self] at hs
      exact hs)
  uniform h a b c := by
    apply Complex.ofReal_injective
    rw [← overlap_self,← overlap_self,overlap,overlap,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := hu (fill t (a,b) h) (fill t (a,b) h) i i a a b b c
    simp only [ite_true,update_fill] at hs
    exact hs

variable [Fintype A]

def stageX (t : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Table n k (A × G)) : Table n k (B × G) :=
  fun s => ∑ a, M ((s.1 t).1,s.2.1) a * u (update s.1 t (a.1,(s.1 t).2),a.2,s.2.2)

omit [Fintype G] in
theorem stageX_entry (t : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Table n k (A × G)) (x : Pairs n k) (b : B) :
    entry (stageX t M u) x b =
      ∑ a, M ((x t).1,b) a • entry u (update x t (a.1,(x t).2)) a.2 := by
  funext z
  simp only [entry,stageX,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem TraceLaw.applyX (hu : TraceLaw t u) (M : Matrix (Fin k × B) (Fin k × A) ℂ) :
    TraceLaw t (stageX t M u) := by
  intro x y a b l m i j z
  simp only [stageX_entry,update_self,update_idem,overlap_sum_left,overlap_sum_right,
    overlap_smul_left,overlap_smul_right, Finset.mul_sum]
  by_cases he : i = j
  · rw [ite_eq_left he]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
      rw [hu x y s.2 r.2 s.1 r.1 i j z,ite_eq_left he]
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    rw [hu x y s.2 r.2 s.1 r.1 i j z,ite_eq_right he,mul_zero,mul_zero]


end QuantumSwitch.Accuracy.Optimal.Moderate
