import Accuracy.Lower.Past.Letters
import Accuracy.Lower.Past.Centered
import Accuracy.Lower.Frame.Fresh
import Accuracy.Lower.Frame.Coercive

/-!
# The fresh-half average as a sum of squared norms
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n : ℕ} {s : Fin n} {V : Type}
  (L : (Head k s → ℂ) →ₗ[ℂ] (V → ℂ))

def copies : (Head k s → ℂ) →ₗ[ℂ] (Frame.Pair k × V → ℂ) where
  toFun u p := bell k * L (unitY s p.1.1 p.1.2 u) p.2
  map_add' u v := by funext p; simp [mul_add]
  map_smul' z u := by funext p; simp [mul_left_comm]

theorem copies_apply (u : Head k s → ℂ) (a b : Fin k) (r : V) :
    copies L u ((a,b),r) = bell k * L (unitY s a b u) r := rfl

theorem unit_single (x : Head k s) (i a b : Fin k) :
    unitY s a b (Pi.single (setY x i) 1) =
      if b = i then Pi.single (setY x a) 1 else 0 := by
  funext y
  have he : Y y = a ∧ setY y b = setY x i ↔ b = i ∧ y = setY x a := by
    constructor
    · rintro ⟨hy,he⟩
      have hu := congrArg Y he
      have hv := congrArg (fun z => setY z a) he
      simp only [Y_setY] at hu
      simp only [setY_setY] at hv
      exact ⟨hu,by rw [← hv,← hy,setY_Y]⟩
    · rintro ⟨rfl,rfl⟩
      simp
  simp only [unitY_apply,Pi.single_apply,ite_apply,Pi.zero_apply,← ite_and,he]

variable [Fintype V]

theorem copies_weight (u : Head k s → ℂ) :
    weight (copies L u) =
      (k : ℝ)⁻¹ * ∑ a, ∑ b, weight (L (unitY s a b u)) := by
  simp only [weight,Fintype.sum_prod_type,copies_apply,norm_mul,mul_pow,bell_norm_sq,
    Finset.mul_sum]

theorem copies_inner (u v : Head k s → ℂ) :
    overlap (copies L u) (copies L v) =
      (k : ℂ)⁻¹ * ∑ a, ∑ b, overlap (L (unitY s a b u)) (L (unitY s a b v)) := by
  have hc : conj (bell k) = bell k := by simp [bell]
  simp only [overlap,Fintype.sum_prod_type,copies_apply,map_mul,hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [← bell_sq k]
  ring

theorem copies_singles (x y : Head k s) (j : Fin k) :
    overlap (copies L (Pi.single (setY x j) 1)) (copies L (Pi.single (setY y j) 1)) =
      (k : ℂ)⁻¹ * ∑ a, overlap (L (Pi.single (setY x a) 1)) (L (Pi.single (setY y a) 1)) := by
  rw [copies_inner]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [unit_single]
  · intro b _ hb
    simp [unit_single,hb]
  · simp

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
