import Paper.Lower.Environment.Subset
import Paper.Lower.Environment.Domination
import QuantumSwitch.Young.Trace

/-!
# Symmetric and alternating projection tests on ordered subsets
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Equiv Young Young.Orbit

variable {s k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The orthogonal projection onto the vectors of swap eigenvalue a inside S. -/
structure Tests (a : ℝ) (S : Finset (Fin s)) (M : CMatrix (Words s R)) : Prop extends
    IsTest M where
  image : ∀ v, SymmetricOn (wires R s) a S (M *ᵥ v)
  fixed : ∀ v, SymmetricOn (wires R s) a S v → M *ᵥ v = v

theorem test_of_action {M : CMatrix R} (h : Projector M.toLin') : IsTest M := by
  constructor
  · refine matrix_ext fun v => ?_
    let w := Mᴴ *ᵥ v - M *ᵥ v
    have he : overlap v (M *ᵥ w) = overlap (M *ᵥ v) w := h.adjoint _ _
    rw [adjoint_pair] at he
    have hz : overlap w w = 0 := by
      change overlap (Mᴴ *ᵥ v - M *ᵥ v) w = _
      rw [overlap_sub_left, he, sub_self]
    rw [overlap_self, Complex.ofReal_eq_zero] at hz
    exact sub_eq_zero.mp (zero_of_weight hz)
  · exact matrix_ext fun v => by rw [← Matrix.mulVec_mulVec]; exact h.square v

def enumerate (S : Subsets s k) := S.val.orderEmbOfFin (subset_card S)

theorem enumerate_mem (S : Subsets s k) (i : Fin k) : enumerate S i ∈ S.val :=
  S.val.orderEmbOfFin_mem _ _

theorem enumerate_onto (S : Subsets s k) (i : Fin s) (hi : i ∈ S.val) :
    ∃ j, enumerate S j = i := by
  change i ∈ Set.range (S.val.orderEmbOfFin (subset_card S))
  rwa [Finset.range_orderEmbOfFin]

omit [Fintype R] [DecidableEq R] in
theorem swap_overwrite (f : Fin k ↪o Fin s) (x : Words s R) (y : Words k R) (i j : Fin k) :
    overwrite f.toEmbedding x (y ∘ swap i j) =
      overwrite f.toEmbedding x y ∘ swap (f i) (f j) := by
  funext p
  by_cases h : ∃ t, f.toEmbedding t = p
  · obtain ⟨t,rfl⟩ := h
    have he : swap (f i) (f j) (f.toEmbedding t) = f.toEmbedding (swap i j t) := by
      change swap (f i) (f j) (f t) = f (swap i j t)
      by_cases hi : t = i
      · simp [hi]
      by_cases hj : t = j
      · simp [hj]
      rw [swap_apply_of_ne_of_ne (f.injective.ne hi) (f.injective.ne hj),
        swap_apply_of_ne_of_ne hi hj]
    rw [Function.comp_apply, he, overwrite_in, overwrite_in, Function.comp_apply]
  · have hp : ∀ t, f.toEmbedding t ≠ p := not_exists.mp h
    rw [Function.comp_apply, swap_apply_of_ne_of_ne (show p ≠ f i from (hp i).symm)
        (show p ≠ f j from (hp j).symm),
      overwrite_out _ hp, overwrite_out _ hp]

theorem subset_symmetry (a : ℝ) (S : Subsets s k) (v : Words s R → ℂ) :
    SymmetricOn (wires R s) a S.val v ↔
      ∀ x, SymmetricOn (wires R k) a Finset.univ (v ∘ (subwords (enumerate S)).put x) := by
  constructor
  · intro h x i _ j _ hij
    funext y
    have he := congrFun (h _ (enumerate_mem S i) _ (enumerate_mem S j)
      ((enumerate S).injective.ne hij)) (overwrite (enumerate S).toEmbedding x y)
    simp only [Young.S, wires_mul, Pi.smul_apply] at he
    simp only [Young.S, wires_mul, Pi.smul_apply, Function.comp_apply, subwords, swap_overwrite]
    exact he
  · intro h i hi j hj hij
    obtain ⟨i,rfl⟩ := enumerate_onto S i hi
    obtain ⟨j,rfl⟩ := enumerate_onto S j hj
    funext x
    have he := congrFun (h x i (Finset.mem_univ _) j (Finset.mem_univ _)
      (ne_of_apply_ne _ hij)) (x ∘ (enumerate S).toEmbedding)
    simp only [Young.S, wires_mul, Pi.smul_apply, Function.comp_apply, subwords,
      swap_overwrite, overwrite_self] at he
    rw [Young.S, wires_mul, Pi.smul_apply]
    exact he

theorem chosen_test [Nonempty R] (f : Fin k ↪o Fin s)
    {M : CMatrix (Words k R)} (h : IsTest M) :
    IsTest (onChosen f M) := by
  apply test_of_action
  have he : (onChosen f M).toLin' = (subwords f).act M :=
    LinearMap.ext (onChosen_apply f M)
  rw [he]
  exact Block.projector _ h.adj h.sq

theorem tests_subset [Nonempty R] {a : ℝ} (S : Subsets s k)
    {M : CMatrix (Words k R)} (h : Tests a Finset.univ M) :
    Tests a S.val (onChosen (enumerate S) M) := by
  refine ⟨chosen_test _ h.toIsTest,?_,?_⟩
  · intro v
    rw [subset_symmetry, onChosen_apply]
    intro x
    have he : ((subwords (enumerate S)).act M v) ∘ (subwords (enumerate S)).put x =
        M *ᵥ (v ∘ (subwords (enumerate S)).put x) :=
      funext fun i => Block.act_on _ _ _ _ i
    rw [he]
    exact h.image _
  · intro v hv
    rw [subset_symmetry] at hv
    rw [onChosen_apply]
    funext x
    have he := congrFun (h.fixed _ (hv x)) ((subwords (enumerate S)).get x)
    rw [Function.comp_apply, Block.put_get] at he
    exact he

end

end QuantumSwitch.Paper.Lower.Environment
