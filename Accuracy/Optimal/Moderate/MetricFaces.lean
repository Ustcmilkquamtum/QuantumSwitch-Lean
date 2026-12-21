import Accuracy.Optimal.Moderate.Samples

/-! # Reading either off-diagonal block in the indices of a derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

def faceValue (d : Bit) (F : Pair k → Pair k → ℂ) (u v : Private k) : ℂ :=
  match u,v with
  | .inl a,.inl b =>
    if a.1 = d ∧ b.1 = 1-d then F (a.2.2,b.2.1) (a.2.1,b.2.2) else 0
  | _,_ => 0

theorem face_zero (d : Bit) (u v : Private k) : faceValue d (fun _ _ => 0) u v = 0 := by
  cases u <;> cases v <;> simp [faceValue]

theorem face_fixed_col (d : Bit) (F : Pair k → ℂ) (m : Pair k) (u v : Private k) :
    faceValue d (fun r j => if j = m then F r else 0) u v =
      ∑ l, F l * matrixUnit (Letter.direct d l m) u v := by
  rcases u with (⟨a,i,x⟩|u) <;> rcases v with (⟨b,y,j⟩|v)
  · rw [Finset.sum_eq_single_of_mem (x,y) (Finset.mem_univ _)]
    · simp only [faceValue,matrixUnit,Letter.direct,Matrix.single_apply,Sum.inl.injEq,
        Prod.mk.injEq,mul_ite,mul_one,mul_zero]
      split_ifs <;> grind -ring
    · intro l _ hl
      simp only [matrixUnit,Letter.direct,Matrix.single_apply,Sum.inl.injEq,Prod.mk.injEq]
      split <;> simp_all
      grind -ring
  all_goals simp [faceValue,matrixUnit]

theorem face_fixed_row (d : Bit) (F : Pair k → ℂ) (m : Pair k) (u v : Private k) :
    faceValue d (fun r j => if r = m then F j else 0) u v =
      ∑ l, F l * matrixUnit (Letter.direct d m l) u v := by
  rcases u with (⟨a,i,x⟩|u) <;> rcases v with (⟨b,y,j⟩|v)
  · rw [Finset.sum_eq_single_of_mem (i,j) (Finset.mem_univ _)]
    · simp only [faceValue,matrixUnit,Letter.direct,Matrix.single_apply,Sum.inl.injEq,
        Prod.mk.injEq,mul_ite,mul_one,mul_zero]
      split_ifs <;> grind -ring
    · intro l _ hl
      simp only [matrixUnit,Letter.direct,Matrix.single_apply,Sum.inl.injEq,Prod.mk.injEq]
      split <;> simp_all
      grind -ring
  all_goals simp [faceValue,matrixUnit]

theorem unit_swap (e : Stamp k) (u v : Private k) :
    matrixUnit e v u = matrixUnit e.swap u v := by
  simp [matrixUnit,Matrix.single_apply,and_comm]

def amount (d : Bit) (α : ℝ) (x : Draw k) (r j : Pair k) :=
  if d = 0 then (α:ℂ) * (coord x 0 r * coord x 1 j)
  else (α:ℂ) * (conj (coord x 0 j) * coord x 2 r)

def metricFor (d : Bit) (α : ℝ) (x : Draw k) :=
  metric (if d = 0 then overA α x else overB α x)

theorem direction_metric (neg : Bool) (i : Axis k) (d : Bit) (α : ℝ) (x : Draw k)
    (u v : Private k) :
    direction neg i (fun y => metricFor d α y u v) x =
      faceValue d (fun r j => direction neg i (fun y => amount d α y r j) x) u v +
      faceValue d (fun r j => direction neg i (fun y => conj (amount d α y r j)) x) v u := by
  rcases u with (⟨a,m⟩|u) <;> rcases v with (⟨b,l⟩|v)
  · have cases2 (z : Bit) : z = 0 ∨ z = 1 := by fin_cases z <;> decide
    rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
      rcases cases2 d with rfl|rfl <;>
      simp [faceValue,metricFor,metric,rawMetric,overA,overB,amount,direction_const]
  all_goals simp [faceValue,metricFor,metric,direction_const]


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
