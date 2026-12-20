import Accuracy.Lower.Past.Budget

/-!
# One bounded measurement on the whole private record
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n : ℕ} (C : Protocol k n) {W : Fin n → Type}

abbrev Readings (C : Protocol k n) (W : Fin n → Type) :=
  Σ s : Fin n, (I s → Flag) × Tail C s × W s

def gatherAll (L : ∀ s : Fin n, (I s → Flag) → ((Head k s → ℂ) →ₗ[ℂ] (W s → ℂ))) :
    Rare.Vector C →ₗ[ℂ] (Readings C W → ℂ) where
  toFun v i := L i.1 i.2.1 (slice C i.1 i.2.1 i.2.2.1 v) i.2.2.2
  map_add' u v := by
    funext i
    change L i.1 i.2.1 (slice C i.1 i.2.1 i.2.2.1 u +
      slice C i.1 i.2.1 i.2.2.1 v) i.2.2.2 = _
    rw [map_add]
    rfl
  map_smul' z u := by
    funext i
    change L i.1 i.2.1 (z • slice C i.1 i.2.1 i.2.2.1 u) i.2.2.2 = _
    rw [map_smul]
    rfl

theorem gather_weight [∀ s, Fintype (W s)]
    (L : ∀ s : Fin n, (I s → Flag) → ((Head k s → ℂ) →ₗ[ℂ] (W s → ℂ))) (v : Rare.Vector C) :
    weight (gatherAll C L v) =
      ∑ s : Fin n, ∑ φ : I s → Flag, ∑ t : Tail C s, weight (L s φ (slice C s φ t v)) := by
  rw [weight,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

variable (A : Positions n) (m : ℕ)

def charged := gatherAll (W := TestSpace k) C (fun _ φ => observer A φ k m)

def fresh := gatherAll (W := fun s => Frame.Pair k × TestSpace k s) C
  (fun _ φ => copies (observer A φ k m))

theorem charged_bound (v : Rare.Vector C) : weight (charged C A m v) ≤ weight v := by
  rw [charged,gather_weight]
  refine le_trans ?_ (budget_total A C v)
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => observer_bound _ _ _ _

theorem fresh_small [NeZero k] (v : Rare.Vector C) :
    weight (fresh C A m v) ≤ ((m:ℝ)/(k:ℝ)^2) * weight v := by
  rw [fresh,gather_weight]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_total A C v)
    (by positivity : 0 ≤ (m:ℝ)/(k:ℝ)^2))
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => observer_copies _ _ _ _

theorem fresh_bound [NeZero k] (hm : m ≤ k^2) (v : Rare.Vector C) :
    weight (fresh C A m v) ≤ weight v := by
  have hk : 0 < k := NeZero.pos k
  exact (fresh_small C A m v).trans (mul_le_of_le_one_left (weight_nonneg _)
    ((div_le_one (by positivity : 0 < (k:ℝ)^2)).mpr (by exact_mod_cast hm)))

def centeredTest [NeZero k] (hm : m ≤ k^2) : Test (RecordSpace C) :=
  Test.difference (charged C A m) (fresh C A m) (charged_bound C A m) (fresh_bound C A m hm)

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
