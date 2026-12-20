import Paper.Lower.Pattern.Mixed
import Paper.Lower.Reverse.Preparation

/-!
# Control components of the purified fixed-pattern computation
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open MvPolynomial

variable {T X L : Register} {R : Type} [Fintype R] {n : ℕ}
  (c : Comb T X (L.tensor T) n) (ι : R ↪ T × T) (A B : Finset (Fin n))
  (G : Family T (T × T) n) (z : T × X → ℂ) (l : L)

abbrev Records := (Fin n → T × T) × c.env

/-- The control coordinate is fixed at l. All private records are retained,
with untouched reference and final target as the last two indices. -/
def F (o : Records c) (a b : T) : Polynomial T R :=
  ∑ x, C (z (a,x)) * amp c (slots ι A B G o.1) o.2 (l,b) x

theorem F_hom (hd : Disjoint A B) (o : Records c) (a b : T) :
    BiHom A.card B.card (F c ι A B G z l o a b) := by
  refine BiHom.sum _ fun x _ => ?_
  have hh := amp_hom c (slots ι A B G o.1) o.2 (degree A) (degree B)
    (slots_hom ι A B G hd o.1) (l,b) x
  rw [sum_degree,sum_degree] at hh
  simpa only [zero_add] using (BiHom.const (E := T × R) (K := T) (z (a,x))).mul hh

variable (W V : Matrix (T × R) T ℂ)

theorem F_value (o : Records c) (a b : T) :
    bvalue W V (F c ι A B G z l o a b) =
      prepared c (filling ι A B G W V) z (a,o.1,o.2,l,b) := by
  rw [prepared_apply, F, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, value_const]
  have he := amp_value W V c (slots ι A B G o.1) o.2
  simp only [slots_value] at he
  exact congrArg (z (a,x) * ·) (congrFun (congrFun he (l,b)) x)

variable [DecidableEq R]

/-- The two lists select disjoint positions, so the mixed product rule
contains no repeated slot. -/
theorem F_mixed (hd : Disjoint A B) (o : Records c) (a b : T) (i j : Entry T R) :
    bvalue W V (mixed i j (F c ι A B G z l o a b)) =
      ∑ p ∈ A, ∑ t ∈ B, prepared c (inserted (filling ι A B G W V) p t
        (unitSlot ι i) (unitSlot ι j)) z (a,o.1,o.2,l,b) := by
  simp only [F,mixed,map_sum,pderiv_C_mul,map_mul,value_const]
  have hh (x : X) := mixed_amp c ι A B G W V hd o.1 o.2 i j x (l,b)
  unfold mixed at hh
  simp only [hh, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ =>
    (prepared_apply c _ z a o.1 o.2 (l,b)).symm

end

end QuantumSwitch.Paper.Lower.Pattern
