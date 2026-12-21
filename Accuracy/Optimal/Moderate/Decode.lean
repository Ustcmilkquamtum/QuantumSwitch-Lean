import Accuracy.Optimal.Moderate.Deferred

/-!
# Revealing the captured input and the fresh coordinate

The stage is selected by the inverse metric. The input copy is arbitrary
and is not a label of the emitted record.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
variable {k : ℕ} [NeZero k]

def rate (p : ℝ) (d : Bit) : ℝ := if d = 0 then 1 else p

def stage (d : Bit) : Fin 3 := if d = 0 then 0 else 1

def face (V : Basis k) (d c : Bit) (j : Fin k) : Target k → ℂ :=
  if d = 0 then ket (1,c,j) else out V c j

omit [NeZero k] in
theorem face_pair (V : Basis k) (d c b : Bit) (i j : Fin k) :
    overlap (face V d c i) (face V d b j) = if (c,i) = (b,j) then 1 else 0 := by
  by_cases hd : d = 0 <;> simp [face,hd]

def exposed (p : ℝ) (V : Basis k) (d : Bit) (r : Pair k) : CMatrix (Target k) :=
  Matrix.of fun y u => if u.1 = stage d ∧ r.1 = u.2.2 then
    bell k * coeff (rate p d) * face V d u.2.1 r.2 y else 0

theorem decode_query (G : Geometry k) (p : ℝ) (V : Basis k) (d : Bit) (r : Pair k)
    (y u : Target k) :
    ∑ e, G.decode d r e * query G.L p V e y u = exposed p V d r y u := by
  have he : ∑ e, G.decode d r e * query G.L p V e y u =
      ∑ i, (G.decode d * G.liftMatrix) r i * query 1 p V i y u := by
    rw [← lift_query G p V]
    simp only [changeRecord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [he,G.decode_lift]
  have h : (∑ i, selectColour k d r i * query 1 p V i y u) = query 1 p V (.inl (d,r)) y u := by
    simp [selectColour,ite_mul]
  rw [h,query_left]
  rcases u with ⟨a,c,x⟩
  rcases r with ⟨i,j⟩
  fin_cases d <;> fin_cases a <;>
    simp [active, Matrix.one_apply,ite_and,display,exposed,rate,face,stage,
      coeff,mul_ite,mul_assoc,mul_left_comm,mul_comm]

variable {R S : Type} [Fintype R] [DecidableEq R]

theorem decode_seen (G : Geometry k) (p : ℝ) (V : Basis k) (d : Bit)
    (M : Matrix S (R × Pair k) ℂ) :
    seen (query G.L p V) (M * ((1 : CMatrix R) ⊗ₖ G.decode d)) =
      seen (exposed p V d) M := by
  ext ⟨a,y⟩ ⟨r,x⟩
  have he (e : Private k) : (M * ((1 : CMatrix R) ⊗ₖ G.decode d)) a (r,e) =
      ∑ t, M a (r,t) * G.decode d t e := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  simp only [seen, Matrix.of_apply, he, ← decode_query G p V d, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype R] [DecidableEq R] [NeZero k] in
theorem exposed_seen (p : ℝ) (V : Basis k) (d : Bit) (M : Matrix S (R × Pair k) ℂ)
    (a : S) (y : Target k) (r : R) (u : Target k) :
    seen (exposed p V d) M (a,y) (r,u) =
      if u.1 = stage d then
        (bell k * coeff (rate p d)) *
          ∑ j, face V d u.2.1 j y * M a (r,u.2.2,j)
      else 0 := by
  by_cases hu : u.1 = stage d
  · simp [seen,exposed,hu,Fintype.sum_prod_type,mul_ite,Finset.mul_sum,
      mul_assoc,mul_comm,mul_left_comm]
  · simp [seen,exposed,hu]

end QuantumSwitch.Accuracy.Optimal.Moderate
