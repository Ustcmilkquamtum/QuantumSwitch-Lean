import Accuracy.Optimal.Precision.Types

/-!
# Retraction and the input link

The same retraction precedes each of the two active channels. It fixes
all code coherences and records an exceptional input only on the
complement. A then applies the inverse link at stage one. The reset
record is untouched by all private tests.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def codePort (u : Code k K) : Port k K :=
  (u.1,if u.2.1 = 0 then 0 else 1,u.2.2)

def flag (x : Port k K) : Reset k K := if x.2.1.val < 2 then none else some x

def point [NeZero k] [NeZero K] (x : Port k K) : Code k K :=
  if x.2.1.val < 2 then (x.1,if x.2.1 = 0 then 0 else 1,x.2.2)
  else ((0,0),0,0,0)

@[simp] theorem flag_codePort (u : Code k K) : flag (codePort u) = none := by
  rcases u with ⟨a,r,c,x⟩
  fin_cases r <;> rfl

@[simp] theorem point_codePort [NeZero k] [NeZero K] (u : Code k K) :
    point (codePort u) = u := by
  rcases u with ⟨a,r,c,x⟩
  fin_cases r <;> rfl

theorem point_inverse [NeZero k] [NeZero K] {x : Port k K} (h : flag x = none) :
    codePort (point x) = x := by
  rcases x with ⟨a,r,c,i⟩
  fin_cases r <;> first | rfl | contradiction

theorem flag_point [NeZero k] [NeZero K] (x y : Port k K) :
    flag x = flag y ∧ point x = point y ↔ x = y := by
  constructor
  · rintro ⟨h,e⟩
    cases hx : flag x with
    | none =>
      exact (point_inverse hx).symm.trans
        ((congrArg codePort e).trans (point_inverse (h.symm.trans hx)))
    | some z =>
      have hy : flag y = some z := h.symm.trans hx
      simp only [flag] at hx hy
      split_ifs at hx hy
      simp_all
  · rintro rfl
    exact ⟨rfl,rfl⟩

def retract [NeZero k] [NeZero K] (f : Reset k K) : Matrix (Code k K) (Port k K) ℂ :=
  Matrix.of fun u x => if f = flag x ∧ u = point x then 1 else 0

theorem retract_code [NeZero k] [NeZero K] (f : Reset k K) (u v : Code k K) :
    retract f u (codePort v) = if f = none ∧ u = v then 1 else 0 := by
  simp [retract]

theorem retract_mul [NeZero k] [NeZero K] {Y : Type} (A : Matrix Y (Code k K) ℂ)
    (f : Reset k K) (y : Y) (x : Port k K) :
    (A * retract f) y x = if f = flag x then A y (point x) else 0 := by
  by_cases h : f = flag x <;> simp [Matrix.mul_apply, retract, h]

theorem retract_iso (k K : ℕ) [NeZero k] [NeZero K] :
    (∑ f : Reset k K, (retract f)ᴴ * retract f) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, retract_mul, Matrix.one_apply]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Matrix.conjTranspose_apply,
    retract, Matrix.of_apply]
  by_cases h : y = x
  · simp [h]
  · simp [h, Ne.symm h, flag_point]

/-- Apply a matrix conditional on the tag and stage. -/
def controlled (D : Tag K → Bit → CMatrix (Data k)) : CMatrix (Code k K) :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 then
    D x.1 x.2.1 x.2.2 y.2.2 else 0

theorem controlled_mul (D E : Tag K → Bit → CMatrix (Data k)) :
    controlled D * controlled E = controlled (fun a r => D a r * E a r) := by
  ext ⟨a,r,u⟩ ⟨b,t,v⟩
  by_cases h : a = b <;> by_cases h' : r = t <;>
    simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, ite_mul, h, h']

theorem controlled_adjoint (D : Tag K → Bit → CMatrix (Data k)) :
    (controlled D)ᴴ = controlled (fun a r => (D a r)ᴴ) := by
  ext ⟨a,r,u⟩ ⟨b,t,v⟩
  by_cases h : a = b <;> by_cases h' : r = t <;>
    simp [controlled, h, h', apply_ite (starRingEnd ℂ)] <;> grind

theorem controlled_one (k K : ℕ) :
    controlled (k := k) (K := K) (fun _ _ => 1) = 1 := by
  ext ⟨a,r,u⟩ ⟨b,t,v⟩
  simp [controlled, Matrix.one_apply, ite_and]

def twist (T : Links k K) : CMatrix (Code k K) :=
  controlled (fun a r => if r = 0 then 1 else (T a).valᴴ)

theorem twist_iso (T : Links k K) : (twist T)ᴴ * twist T = 1 := by
  rw [twist, controlled_adjoint, controlled_mul, ← controlled_one k K]
  congr 1
  funext a r
  split
  · simp
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (T a).property

theorem twist_row {Y : Type} (T : Links k K) (A : Matrix Y (Code k K) ℂ)
    (y : Y) (a : Tag K) (r : Bit) (v : Data k) :
    (A * twist T) y (a,r,v) =
       if r = 0 then A y (a,0,v) else
         ∑ u : Data k, A y (a,r,u) * conj ((T a).val v u) := by
  rcases v with ⟨c,i⟩
  fin_cases c <;> by_cases h : r = 0 <;>
    simp [twist, controlled, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_and,
      h, Matrix.one_apply]

end QuantumSwitch.Accuracy.Optimal.Precision
