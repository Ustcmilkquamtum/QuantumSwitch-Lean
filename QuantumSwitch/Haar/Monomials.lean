import QuantumSwitch.Haar.Columns
import QuantumSwitch.Young.Restriction

/-! # Words as ordered coefficient tensors for commuting variables -/

open Finset MvPolynomial Equiv
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n : ℕ}

def mon (a : Fin n → E) (b : Fin n → K) : Poly E K :=
  ∏ r, X (a r, b r)

theorem mon_empty (a : Fin 0 → E) (b : Fin 0 → K) : mon a b = 1 := by
  simp [mon]

theorem mon_step (a : Fin (n+1) → E) (b : Fin (n+1) → K) :
    mon a b = X (a (Fin.last n), b (Fin.last n)) * mon (Young.trim a) (Young.trim b) := by
  rw [mon,Fin.prod_univ_castSucc,mul_comm]
  rfl

theorem mon_last (a : Fin n → E) (b : Fin n → K) (x : E) (i : K) :
    mon (Fin.snoc a x) (Fin.snoc b i) = X (x,i) * mon a b := by
  rw [mon_step]
  have he {α : Type} (v : Fin n → α) (z : α) : Young.trim (Fin.snoc v z) = v := by
    ext r
    simp [Young.trim]
  simp only [Fin.snoc_last,he]

theorem mon_homogeneous (a : Fin n → E) (b : Fin n → K) : (mon a b).IsHomogeneous n := by
  induction n with
  | zero => rw [mon_empty]; exact isHomogeneous_one _ _
  | succ n ih =>
    rw [mon_step]
    exact homogeneous_X_mul _ (ih _ _)

theorem mon_induction {p : Poly E K} {P : Poly E K → Prop}
    (h₀ : P 0) (ha : ∀ p q, P p → P q → P (p+q))
    (hs : ∀ c : ℂ, ∀ p, P p → P (c • p))
    (hm : ∀ a : Fin n → E, ∀ b : Fin n → K, P (mon a b)) (hp : p.IsHomogeneous n) :
    P p := by
  induction n generalizing P p with
  | zero =>
    rw [← mem_homogeneousSubmodule,homogeneousSubmodule_zero,Submodule.mem_one,
      MvPolynomial.algebraMap_eq] at hp
    obtain ⟨c,rfl⟩ := hp
    have ht := hs c _ (hm Fin.elim0 Fin.elim0)
    rwa [mon_empty,Algebra.smul_def,mul_one] at ht
  | succ n ih =>
    rw [← mem_homogeneousSubmodule,← homogeneousSubmodule_one_pow,pow_succ',
      homogeneousSubmodule_one_pow,homogeneousSubmodule_one_eq_span_X] at hp
    refine Submodule.mul_induction_on hp ?_ ha
    intro m hm' f hf
    induction hm' using Submodule.span_induction with
    | mem m hm' =>
      obtain ⟨⟨x,i⟩,rfl⟩ := hm'
      refine ih (P := fun f => P (X (x,i) * f)) ?_ ?_ ?_ ?_ hf
      · rwa [mul_zero]
      · intro f g hf hg; rw [mul_add]; exact ha _ _ hf hg
      · intro c f hf; rw [mul_smul_comm]; exact hs c _ hf
      · intro a b; rw [← mon_last]; exact hm _ _
    | zero => rwa [zero_mul]
    | add m l _ _ hm hl => rw [add_mul];exact ha _ _ hm hl
    | smul c m _ hm => rw [smul_mul_assoc];exact hs _ _ hm

variable [Fintype E] [DecidableEq E] [DecidableEq K]

theorem R_prod (i j : K) (a : Fin n → E) (b : Fin n → K) (s : Finset (Fin n)) :
    R i j (∏ r ∈ s, X (a r, b r)) =
    ∑ r ∈ s, if j = b r then ∏ l ∈ s, X (a l, Function.update b r i l) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [R_apply]
  | @insert r s hr ih =>
    rw [prod_insert hr,R_mul,R_X,ih,sum_insert hr,mul_sum]
    congr 1
    · rw [prod_insert hr,Function.update_self,ite_mul,zero_mul]
      have h : (∏ l ∈ s, (X (a l, Function.update b r i l) : Poly E K)) =
          ∏ l ∈ s, X (a l,b l) := by
        refine prod_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hr)]
      rw [h]
    apply sum_congr rfl
    intro l hl
    rw [prod_insert hr,Function.update_of_ne (ne_of_mem_of_not_mem hl hr).symm,mul_ite,mul_zero]

theorem R_mon (i j : K) (a : Fin n → E) (b : Fin n → K) :
    R i j (mon a b) = ∑ r, if j = b r then mon a (Function.update b r i) else 0 :=
  R_prod i j a b univ

end QuantumSwitch.Haar
