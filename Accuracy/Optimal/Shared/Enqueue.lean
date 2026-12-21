import Accuracy.Optimal.Shared.Retained

/-! # Inserting a new site at the head of the current list -/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T} {n R : ℕ}

def headEquiv (T : Type) (n : ℕ) : T × Words n T ≃ Words (n+1) T :=
  Fin.consEquiv (fun _ => T)

def enqueue (n R : ℕ) (Q : CMatrix T) :
    Matrix (Words (n+1) T) (T × Words n T) ℂ :=
  (Q ⊗ₖ retained n R Q).submatrix (headEquiv T n).symm id

omit [DecidableEq T] [Fintype T] in
theorem head_word (n : ℕ) (A : CMatrix T) :
    (wordPower (n+1) A).submatrix (headEquiv T n) (headEquiv T n) =
      A ⊗ₖ wordPower n A := by
  ext x y
  rw [submatrix_apply,wordPower,Words.tensor_entry,Fin.prod_univ_succ]
  simp [headEquiv,Fin.consEquiv,wordPower,Words.tensor_entry]

theorem enqueue_head (n R : ℕ) (Q : CMatrix T) :
    (enqueue n R Q).submatrix (headEquiv T n) id = Q ⊗ₖ retained n R Q := by
  ext x y
  simp [enqueue]

theorem enqueue_pull (n R : ℕ) (hq : IsStarProjection Q) (A : CMatrix T) :
    (enqueue n R Q)ᴴ * wordPower (n+1) A * enqueue n R Q =
      (Q * A * Q) ⊗ₖ (retained n R Q * wordPower n A * retained n R Q) := by
  have e := enqueue_head n R Q
  have he := head_word n A
  rw [← (show ((enqueue n R Q).submatrix (headEquiv T n) id)ᴴ *
      (wordPower (n+1) A).submatrix (headEquiv T n) (headEquiv T n) *
        (enqueue n R Q).submatrix (headEquiv T n) id =
          (enqueue n R Q)ᴴ * wordPower (n+1) A * enqueue n R Q by
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]; rfl),
    e,he,conjTranspose_kronecker,
    show Qᴴ = Q from hq.isSelfAdjoint,
    show (retained n R Q)ᴴ = retained n R Q from (retained_proj _ _ hq).isSelfAdjoint,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]

theorem enqueue_effect (n R : ℕ) (hq : IsStarProjection Q) :
    (enqueue n R Q)ᴴ * enqueue n R Q = Q ⊗ₖ retained n R Q := by
  simpa only [wordPower_one,Matrix.mul_one,hq.isIdempotentElem.eq,
    (retained_proj n R hq).isIdempotentElem.eq] using enqueue_pull n R hq 1

theorem enqueue_active (n R : ℕ) (hq : IsStarProjection Q) :
    wordPower (n+1) Q * enqueue n R Q = enqueue n R Q := by
  let e := headEquiv T n
  have he : (wordPower (n+1) Q * enqueue n R Q).submatrix e id =
      (enqueue n R Q).submatrix e id := by
    rw [← submatrix_mul_equiv _ _ e e id,head_word,enqueue_head,← Matrix.mul_kronecker_mul,
      hq.isIdempotentElem.eq,retained_active n R hq]
  ext i j
  simpa using congrArg (fun A => A (e.symm i) j) he

theorem tail_symmetric {s : Finset (Fin (n+1))} (hn : 0 ∉ s)
    {v : Words (n+1) T → ℂ} (hv : SymmetricOn (wires T (n+1)) 1 s v)
    (t : T) :
    ∃ u : Finset (Fin n), u.card = s.card ∧
      SymmetricOn (wires T n) 1 u (fun x => v (Fin.cons t x)) := by
  let u := s.preimage Fin.succ (Fin.succ_injective n).injOn
  have hc : u.card = s.card := by
    classical
    unfold u
    rw [Finset.card_preimage,Finset.filter_true_of_mem]
    intro i
    cases i using Fin.cases with
    | zero => exact fun hi => (hn hi).elim
    | succ j => exact fun _ => ⟨j,rfl⟩
  refine ⟨u,hc,?_⟩
  intro i hi j hj hij
  have h := hv i.succ (Finset.mem_preimage.mp hi) j.succ
    (Finset.mem_preimage.mp hj) ((Fin.succ_injective _).ne hij)
  rw [S,one_smul] at h ⊢
  funext x
  have hx := congrFun h (Fin.cons t x)
  rw [wires_mul] at hx ⊢
  have he : Fin.cons t x ∘ swap i.succ j.succ = Fin.cons t (x ∘ swap i j) := by
    funext a
    cases a using Fin.cases with
    | zero =>
      rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
        (Fin.succ_ne_zero _).symm,Fin.cons_zero,Fin.cons_zero]
    | succ a =>
      rw [Function.comp_apply,(Fin.succ_injective n).swap_apply,Fin.cons_succ,Fin.cons_succ]
      rfl
  rw [he] at hx
  exact hx

theorem enqueue_before (n : ℕ) (hr : 0 < R) (hq : IsStarProjection Q)
    (ξ : T × Words n T → ℂ) : BeforeCut 0 R (enqueue n R Q *ᵥ ξ) := by
  intro s hs hn
  have he : (enqueue n R Q)ᴴ * subsetSym (wires T (n+1)) s = 0 := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,zero_mulVec]
    let w := subsetSym (wires T (n+1)) s *ᵥ v
    have hw (t : T) : retained n R Q *ᵥ (fun x => w (Fin.cons t x)) = 0 := by
      obtain ⟨u,hu,h⟩ := tail_symmetric hn (subsetSym_symmetric _ _ v) t
      have hc : Commute (rowCut T n (R-1)) (wordPower n Q) := rowCut_tensor _ _ _
      rw [retained,hc.eq,← mulVec_mulVec,rowCut_kill_symmetric (by omega : u.card = R-1+1) h,
        mulVec_zero]
    have hp : (Q ⊗ₖ retained n R Q)ᴴ = Q ⊗ₖ retained n R Q := by
      rw [conjTranspose_kronecker,show Qᴴ = Q from hq.isSelfAdjoint,
        show (retained n R Q)ᴴ = retained n R Q from (retained_proj _ _ hq).isSelfAdjoint]
    rw [enqueue,conjTranspose_submatrix,hp]
    funext x
    change (∑ y, _ * w y) = 0
    rw [← (headEquiv T n).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [submatrix_apply,symm_apply_apply,kroneckerMap_apply,id_eq,mul_assoc]
    rw [← Finset.mul_sum]
    change Q x.1 t * (retained n R Q *ᵥ (fun y => w (Fin.cons t y))) x.2 = 0
    rw [hw]; simp
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,subsetSym_adjoint (wires_unitary _ _),conjTranspose_conjTranspose,
    conjTranspose_zero] at hh
  rw [mulVec_mulVec,hh,zero_mulVec]

end QuantumSwitch.Accuracy.Optimal.Shared
