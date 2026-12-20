import Paper.Lower.Environment.Embedding

/-!
# Lifting environment observables to complete comb histories
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {n s m : ℕ} {T X Y : Register} {E R Z : Type} (c : Comb T X Y n)

def records (e : Fin s ↪o Fin n) : Block (Space c E Z) (Words s E) where
  get z := z.2.1 ∘ e
  put z x := (z.1,overwrite e.toEmbedding z.2.1 x,z.2.2)
  get_put z a := funext fun i => overwrite_in _ _ _ _
  put_get z := by
    change (z.1,overwrite e.toEmbedding z.2.1 (z.2.1 ∘ e.toEmbedding),z.2.2) = z
    rw [overwrite_self]
  put_put z a b := by simp

variable [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
  (ι : R ↪ E) (e : Fin s ↪o Fin n)

/-- Act on the active coordinates of a chronological list of records.
The common register need not have the active environment dimension. -/
def lift (M : CMatrix (Words s R)) : Module.End ℂ (Space c E Z → ℂ) :=
  (records c e).act (inflate (words ι s) M)

omit [DecidableEq R] in
theorem lift_of_record (M : CMatrix (Words s R)) (v : Space c E Z → ℂ)
    (z : Space c E Z) (a : Words s R) (ha : z.2.1 ∘ e = ι ∘ a) :
    lift c ι e M v z = ∑ d, M a d * v (z.1,overwrite e.toEmbedding z.2.1 (ι ∘ d),z.2.2) := by
  change (inflate (words ι s) M *ᵥ (v ∘ (records c e).put z)) (z.2.1 ∘ e) = _
  rw [show z.2.1 ∘ e = words ι s a from ha, inflate_row]
  rfl

omit [DecidableEq R] in
theorem lift_zero (M : CMatrix (Words s R)) (v : Space c E Z → ℂ)
    (z : Space c E Z) (h : ∀ a : Words s R, z.2.1 ∘ e ≠ ι ∘ a) :
    lift c ι e M v z = 0 := by
  have he : ∀ a, (records c e).get z ≠ words ι s a := h
  simp only [lift, Block.act_apply, inflate_zero _ he, zero_mul, Finset.sum_const_zero]

def liftLinear : CMatrix (Words s R) →ₗ[ℂ] Module.End ℂ (Space c E Z → ℂ) where
  toFun M := lift c ι e M
  map_add' M N := by
    ext z x
    simp [lift, Block.act_apply, inflate, Matrix.mul_add, Matrix.add_mul, add_mul,
      Finset.sum_add_distrib]
  map_smul' r M := by
    ext z x
    simp [lift, Block.act_apply, inflate, Finset.mul_sum, mul_assoc]

omit [DecidableEq R] in
theorem lift_sub (M N : CMatrix (Words s R)) (v : Space c E Z → ℂ) :
    lift c ι e (M - N) v = lift c ι e M v - lift c ι e N v :=
  DFunLike.congr_fun (map_sub (liftLinear (Z := Z) c ι e) M N) v

omit [DecidableEq R] in
theorem lift_sum {I : Type} (F : I → CMatrix (Words s R)) (S : Finset I)
    (v : Space c E Z → ℂ) :
    lift c ι e (∑ i ∈ S, F i) v = ∑ i ∈ S, lift c ι e (F i) v := by
  change liftLinear c ι e (∑ i ∈ S, F i) v = _
  rw [map_sum, LinearMap.sum_apply]
  rfl

theorem lift_mul (M N : CMatrix (Words s R)) (v : Space c E Z → ℂ) :
    lift c ι e (M * N) v = lift c ι e M (lift c ι e N v) := by
  rw [lift, lift, lift, inflate_mul, Block.act_mul]

theorem lift_one (v : Space c E Z → ℂ)
    (h : ∀ z : Space c E Z, v z ≠ 0 → ∃ a : Words s R, z.2.1 ∘ e = ι ∘ a) :
    lift c ι e 1 v = v := by
  funext z
  by_cases he : ∃ a : Words s R, z.2.1 ∘ e = ι ∘ a
  · obtain ⟨a,ha⟩ := he
    rw [lift_of_record c ι e 1 v z a ha]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← ha]
    change v (z.1,overwrite e.toEmbedding z.2.1 (z.2.1 ∘ e.toEmbedding),z.2.2) = v z
    rw [overwrite_self]
  · rw [lift_zero _ _ _ _ _ _ (not_exists.mp he)]
    exact (not_ne_iff.mp (mt (h z) he)).symm

section Finite

variable [Fintype Z] [Nonempty E]

omit [DecidableEq R] in
theorem lift_adjoint (M : CMatrix (Words s R)) (u v : Space c E Z → ℂ) :
    overlap u (lift c ι e M v) = overlap (lift c ι e Mᴴ u) v := by
  rw [lift, lift, Block.act_adjoint, inflate_adjoint]

theorem lift_projector {M : CMatrix (Words s R)} (ha : Mᴴ = M) (hi : M * M = M) :
    Projector (lift c ι e M : Module.End ℂ (Space c E Z → ℂ)) := by
  constructor
  · intro u v
    rw [lift_adjoint, ha]
  · intro v
    rw [← lift_mul, hi]

end Finite

end

end QuantumSwitch.Paper.Lower.Environment
