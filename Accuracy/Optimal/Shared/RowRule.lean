import Accuracy.Optimal.Shared.Route
import Accuracy.Optimal.Shared.ValueBound
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A common direction average for every release list

There are finitely many lengths in a bounded protocol. Taking a joint
quadrature over all of them allows the same finite weights to be used
before and after summing over private histories.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young Haar

structure RowRule (T : Type) [Fintype T] [DecidableEq T] (q : ℕ) where
  size : ℕ
  weight : Fin size → ℝ
  sample : Fin size → T → ℂ
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j, weight j = 1
  unit : ∀ j, lengthSq (sample j) = 1
  complete : ∀ {n : ℕ}, n ≤ q → ∀ s : Finset (Fin n),
    symDimension (Fintype.card T) s.card •
      (∑ j, weight j • masked s (ray (sample j))) = subsetSym (wires T n) s

theorem rowRule_exists (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (q : ℕ) :
    Nonempty (RowRule T q) := by
  let i := Classical.arbitrary T
  obtain ⟨ι,inst,w,p,hp,hw,he⟩ := finite_quadrature_family unitaryHaarMeasure
    (f := fun a : Σ m : Fin (q+1), RayTests T m.val 0 =>
      fun U => rayTest a.2 (direction i U)) (fun a => rayTest_continuous i a.2)
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι,w ∘ e,fun j => direction i (p (e j)),fun j => hp (e j),
    (Equiv.sum_comp e w).trans hw,fun _ => direction_unit _ _,?_⟩⟩
  intro n hn s
  have hf : (∑ j, (w ∘ e) j • masked s (ray (direction i (p (e j))))) =
      meanMat unitaryHaarMeasure (fun U => masked s (ray (direction i U))) := by
    ext u v
    rw [Matrix.sum_apply,meanMat_apply]
    have h := he ⟨⟨n,Nat.lt_succ_of_le hn⟩,s,u,v,Fin.elim0⟩
    simp only [rayTest,Fintype.prod_empty,one_mul] at h
    simp only [Matrix.smul_apply,Function.comp_apply]
    exact (Equiv.sum_comp e (fun j => w j • masked s (ray (direction i (p j))) u v)).trans h
  rw [hf,masked_direction_mean]

theorem symDimension_mono {k : ℕ} (hk : 0 < k) : Monotone (symDimension k) := by
  intro r h hr
  unfold symDimension
  rw [Nat.choose_symm_of_eq_add (a := r) (b := k-1) (by omega : k+r-1 = r+(k-1)),
    Nat.choose_symm_of_eq_add (a := h) (b := k-1) (by omega : k+h-1 = h+(k-1))]
  exact_mod_cast Nat.choose_le_choose (k-1) (by omega : k+r-1 ≤ k+h-1)

variable {T : Type} [Fintype T] [DecidableEq T] {n q : ℕ}

theorem boost_expand (n : ℕ) (w : T → ℂ) (θ : ℝ) :
    wordPower n (boost w θ) =
      ∑ s : Finset (Fin n), (Real.exp θ - 1)^s.card • masked s (ray w) := by
  rw [boost,add_comm (1 : CMatrix T),wordPower_affine]
  simp only [masked_one,Matrix.mul_one]

theorem RowRule.expand [Nonempty T] (F : RowRule T q) (hn : n ≤ q) (θ : ℝ) :
    ∑ j, F.weight j • wordPower n (boost (F.sample j) θ) =
      ∑ r ∈ Finset.range (n+1),
        ((Real.exp θ - 1)^r / symDimension (Fintype.card T) r) •
          symTotal (wires T n) r := by
  simp_rw [boost_expand,Finset.smul_sum]
  rw [Finset.sum_comm,← Finset.powerset_univ,Finset.sum_powerset,
    Finset.card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [symTotal,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← F.complete hn s,(Finset.mem_powersetCard.mp hs).2,smul_smul,
    div_mul_cancel₀ _ (symDimension_pos Fintype.card_pos r).ne',Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end QuantumSwitch.Accuracy.Optimal.Shared
