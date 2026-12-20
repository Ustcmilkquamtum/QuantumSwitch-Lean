import Accuracy.Lower.Frame.Path

/-!
# Separable metric polynomials

A word is the product of one metric entry per selected occurrence of
a channel. A diagram pairs two words with a coefficient array on the
two exposed indices. Both the compressed cross operator and its mixed
response depend linearly on this array. The coefficients are free of
the private metrics, so their Haar averages can be taken first.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {J : Type} [Fintype J]

structure Word (k : ℕ) where
  n : ℕ
  slots : Finset (Fin n)
  h : Fin n → Private k
  g : Fin n → Private k

namespace Word

def value (w : Word k) (Z : CMatrix (Pair k)) := path w.slots w.h w.g Z

def diff (w : Word k) (Z : CMatrix (Pair k)) (p r : Pair k) :=
  variation w.slots w.h w.g Z p r

def direction (w : Word k) (Z P : CMatrix (Pair k)) (p i : Pair k) :=
  ∑ r, P i r * w.diff Z p r

def entry (p r : Pair k) : Word k where
  n := 1
  slots := Finset.univ
  h _ := .inl (0,p.1,r.1)
  g _ := .inl (1,p.2,r.2)

@[simp] theorem entry_value (p r : Pair k) (Z : CMatrix (Pair k)) :
    (entry p r).value Z = Z p r := by
  simp [entry,value,path,metric,rawMetric]

@[simp] theorem entry_diff (p r : Pair k) (Z : CMatrix (Pair k)) (u s : Pair k) :
    (entry p r).diff Z u s = if u = p ∧ s = r then 1 else 0 := by
  simp [entry,diff,variation,selected,insertion,Matrix.single_apply,Prod.ext_iff,
    and_assoc,and_left_comm]

@[simp] theorem entry_direction (p r : Pair k) (Z P : CMatrix (Pair k)) (u i : Pair k) :
    (entry p r).direction Z P u i = if u = p then P i r else 0 := by
  by_cases hu : u = p <;> simp [direction,hu]

end Word

abbrev Array2 (k : ℕ) (J : Type) := J → Pair k → Pair k → ℂ

structure Diagram (k : ℕ) (J : Type) where
  first : J → Word k
  second : J → Word k

namespace Diagram

def read (d : Diagram k J) (Z W : CMatrix (Pair k)) (i j : Pair k) : Array2 k J →ₗ[ℂ] ℂ where
  toFun a := ∑ e, a e i j * ((d.first e).value Z * (d.second e).value W)
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' z a := by simp [Finset.mul_sum,mul_assoc]

def derivative (d : Diagram k J) (Z W : CMatrix (Pair k)) (p r l i j : Pair k) :
    Array2 k J →ₗ[ℂ] ℂ where
  toFun a := ∑ e, a e i j * ((d.first e).diff Z p r * (d.second e).diff W p l)
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' z a := by simp [Finset.mul_sum,mul_assoc]

def response (d : Diagram k J) (I : Finset (Pair k)) (Z W P D : CMatrix (Pair k)) :
    Array2 k J →ₗ[ℂ] ℂ :=
  ((k : ℂ)⁻¹)^3 • ∑ p ∈ I, ∑ l, ∑ r, ∑ i, ∑ j,
    (P i r * D j l) • d.derivative Z W p r l i j

theorem response_apply (d : Diagram k J) (I : Finset (Pair k)) (Z W P D : CMatrix (Pair k))
    (a : Array2 k J) :
    d.response I Z W P D a =
      ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ l, ∑ r, ∑ i, ∑ j, P i r * D j l *
        ∑ e, a e i j * ((d.first e).diff Z p r * (d.second e).diff W p l) := by
  simp only [response,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  rfl

private theorem contract (P D : CMatrix (Pair k)) (f g : Pair k → ℂ)
    (c : Pair k → Pair k → ℂ) :
    (∑ l, ∑ r, ∑ i, ∑ j, P i r * D j l * (c i j * (f r * g l))) =
      ∑ i, ∑ j, c i j * ((∑ r, P i r * f r) * ∑ l, D j l * g l) := by
  have he : ∀ i j r l, P i r * D j l * (c i j * (f r * g l)) =
      c i j * (P i r * f r * (D j l * g l)) := fun _ _ _ _ => by ring
  simp only [he, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv => lhs; arg 2; ext r; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem response_direction (d : Diagram k J) (I : Finset (Pair k)) (Z W P D : CMatrix (Pair k))
    (a : Array2 k J) :
    d.response I Z W P D a =
      ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ e, ∑ i, ∑ j, a e i j *
        ((d.first e).direction Z P p i * (d.second e).direction W D p j) := by
  rw [response_apply]
  apply congrArg (((k : ℂ)⁻¹)^3 * ·)
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.mul_sum]
  conv => lhs; arg 2; ext l; arg 2; ext r; arg 2; ext i; rw [Finset.sum_comm]
  conv => lhs; arg 2; ext l; arg 2; ext r; rw [Finset.sum_comm]
  conv => lhs; arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ =>
    contract P D ((d.first e).diff Z p) ((d.second e).diff W p) (a e)

end Diagram
end QuantumSwitch.Accuracy.Lower.Frame
