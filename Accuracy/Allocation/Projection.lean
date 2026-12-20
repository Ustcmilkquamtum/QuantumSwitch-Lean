import Accuracy.Allocation.Cauchy
import Accuracy.Allocation.Test.Bell

/-! # The common visible sector and the returned flag -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]

theorem mass_pick (X : Matrix A B ℂ) (Y : Matrix D E ℂ) (f : A × B → D × E)
    (hf : Function.Injective f) (he : ∀ p, X p.1 p.2 = Y (f p).1 (f p).2) : mass X ≤ mass Y := by
  classical
  rw [mass_abs,mass_abs]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image f)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_image hf.injOn]
  exact le_of_eq (Finset.sum_congr rfl fun p _ => by rw [he p])

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {m : ℕ}

omit [DecidableEq I] in
theorem mass_retained (C : Layout I T) (X : Opened I T m) : mass (retained C X) ≤ mass X := by
  refine mass_pick _ _ (fun p => (p.1,((0,C.F p.2.2),p.2.1))) ?_ (fun _ => rfl)
  rintro ⟨x,i,j⟩ ⟨y,a,b⟩
  simp [Layout.F,and_comm,and_assoc]

omit [DecidableEq I] in
theorem mass_flag (C : Layout I T) (c : Color) (X : Inserted I T m) :
    mass (flag C c X) ≤ mass X := by
  refine mass_pick _ _ (fun p => ((p.1.1.1,p.1.2),(1,C.E c p.1.1.2))) ?_ (fun _ => rfl)
  rintro ⟨⟨⟨x,i⟩,w⟩,⟨⟩⟩ ⟨⟨⟨y,j⟩,v⟩,⟨⟩⟩
  simp [Layout.E,and_comm,and_left_comm,and_assoc]

omit [DecidableEq I] in
theorem mass_rest (C : Layout I T) (X : Inserted I T m) : mass (rest C X) ≤ mass X := by
  refine mass_pick _ _ (fun p => (p.1,(0,C.s))) ?_ (fun _ => rfl)
  rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  simp

omit [DecidableEq I] in
theorem mass_restricted (C : Layout I T) (c : Color) (X : Opened I T m) :
    mass (restricted C c X) ≤ mass X := by
  rw [mass_abs,mass_abs]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [restricted,Matrix.of_apply]
  split
  · exact le_rfl
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sq_nonneg]

omit [Fintype I] [DecidableEq I] in
theorem sector_inter (C : Layout I T) (p : Fin 2 × T) :
    sector C 0 p ∧ sector C 1 p ↔ ∃ i, p = (0,C.F i) := by
  rcases p with ⟨b,y⟩
  constructor
  · rintro ⟨⟨rfl,h⟩,⟨_,k⟩⟩
    rcases h with (⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩)
    · simp [Layout.D,Layout.E,Layout.F] at k
    · simp [Layout.D,Layout.E,Layout.F] at k
    · exact ⟨i,rfl⟩
  · rintro ⟨i,h⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨⟨h.1,Or.inr (Or.inr ⟨i,h.2⟩)⟩,⟨h.1,Or.inr (Or.inr ⟨i,h.2⟩)⟩⟩

omit [DecidableEq I] in
theorem restricted_cross (C : Layout I T) (X Y : Opened I T m) :
    restricted C 1 Y * (restricted C 0 X)ᴴ = retained C Y * (retained C X)ᴴ := by
  ext p q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  symm
  let f : Pair I → (Fin 2 × T) × I := fun t => ((0,C.F t.2),t.1)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [f,Layout.F,and_comm]
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro y hy
    have h : ¬ (sector C 0 y.1 ∧ sector C 1 y.1) := by
      intro h
      obtain ⟨i,hi⟩ := (sector_inter _ _).mp h
      exact hy ⟨(y.2,i),Prod.ext hi.symm rfl⟩
    by_cases hk : sector C 0 y.1
    · simp [restricted,show ¬ sector C 1 y.1 from fun he => h ⟨hk,he⟩]
    · simp [restricted,hk]
  · intro t
    have hs : sector C 0 (f t).1 ∧ sector C 1 (f t).1 :=
      (sector_inter _ _).mpr ⟨t.2,rfl⟩
    simp only [restricted,Matrix.of_apply,Matrix.conjTranspose_apply,
      ite_eq_left hs.1,ite_eq_left hs.2]
    rfl

theorem shared_cross [Nonempty I] (X Y : Flag I m) :
    shared Y * (shared X)ᴴ = Y * Xᴴ := by
  ext p q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  conv_rhs => rw [Fintype.sum_unique]
  rw [Fintype.sum_prod_type]
  simp only [shared,Matrix.of_apply,Matrix.conjTranspose_apply,apply_ite,star_zero,ite_mul,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,star_mul',Test.bell_real]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : (Fintype.card I : ℂ) * (bellScale I * bellScale I) = 1 := by
    rw [Test.bell_square,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc
    _ = ((Fintype.card I : ℂ) * (bellScale I * bellScale I)) * (Y p () * star (X q ())) := by ring
    _ = _ := by rw [he,one_mul]

theorem mass_shared [Nonempty I] (X : Flag I m) : mass (shared X) = mass X := by
  rw [mass,mass,shared_cross]

end QuantumSwitch.Accuracy.Allocation
