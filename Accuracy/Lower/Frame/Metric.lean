import Accuracy.Lower.Frame.Signal

/-!
# Metric entries and the insertion in a differentiated slot

We include the orthogonal reset record in both the raw and the
physical coordinates. Its metric is independent of the active block.
The two factors of the inverse filter cancel before differentiating.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

variable {k : ℕ}

def rawMetric (Z : CMatrix (Pair k)) : CMatrix (Record k) :=
  Matrix.of fun i j =>
    if i.1 = j.1 then (if i.2 = j.2 then 1 else 0)
    else if i.1 = 0 then Z (i.2.1,j.2.1) (i.2.2,j.2.2)
    else conj (Z (j.2.1,i.2.1) (j.2.2,i.2.2))

def metric (Z : CMatrix (Pair k)) : CMatrix (Private k) :=
  Matrix.fromBlocks (rawMetric Z) 0 0 (1 : CMatrix (Record k))

def insertion (u r : Pair k) : CMatrix (Private k) :=
  Matrix.single (.inl (0,u.1,r.1)) (.inl (1,u.2,r.2)) 1

def selectColour (k : ℕ) (d : Bit) : Matrix (Pair k) (Private k) ℂ :=
  Matrix.of fun p e => if e = .inl (d,p) then 1 else 0

theorem select_product (u r : Pair k) :
    (selectColour k 0)ᴴ * (rawSignal u (unitEntry r) * selectColour k 1) =
      insertion u r := by
  rcases u with ⟨x,y⟩
  rcases r with ⟨i,j⟩
  ext (⟨a,u,v⟩|p) (⟨b,w,z⟩|q)
  · by_cases ha : a = 0 <;> by_cases hb : b = 1 <;>
      simp [Matrix.mul_apply, selectColour, insertion, Matrix.single_apply, ha, hb]
    simp [rawSignal, unitEntry, ite_and]
    all_goals grind
  all_goals simp [Matrix.mul_apply,selectColour,insertion]

namespace Geometry

def flat (k : ℕ) [NeZero k] : Geometry k where
  Z := 0
  L := 1
  R := 1
  inv := Matrix.one_mul _
  diagonal := fun _ _ _ => by simp [Matrix.one_apply]
  off := fun _ _ _ _ => by simp
  bound := by norm_num

def liftMatrix (G : Geometry k) : CMatrix (Private k) :=
  Matrix.fromBlocks G.L 0 0 (1 : CMatrix (Record k))

theorem gram_raw (G : Geometry k) : G.Lᴴ * G.L = rawMetric G.Z := by
  ext ⟨a,x,i⟩ ⟨b,y,j⟩
  fin_cases a <;> fin_cases b
  · exact G.diagonal _ _ _
  · exact G.off _ _ _ _
  · have h := congrArg (fun M => M (1,x,i) (0,y,j))
      (Matrix.posSemidef_conjTranspose_mul_self G.L).isHermitian.eq
    rw [Matrix.conjTranspose_apply,G.off] at h
    exact h.symm
  · exact G.diagonal _ _ _

theorem gram_metric (G : Geometry k) : G.liftMatrixᴴ * G.liftMatrix = metric G.Z := by
  rw [liftMatrix,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,metric]
  simp [G.gram_raw]

theorem decode_lift (G : Geometry k) (d : Bit) :
    G.decode d * G.liftMatrix = selectColour k d := by
  ext i (j|j)
  · simpa [Matrix.mul_apply, Fintype.sum_sum_type,decode,liftMatrix,selectColour,
      Matrix.one_apply, eq_comm] using congrArg (fun M => M (d,i) j) G.inv
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,decode,liftMatrix,selectColour]

theorem cancel_signal (G : Geometry k) (u r : Pair k) :
    G.liftMatrixᴴ * (G.signal 0 1 u (unitEntry r) * G.liftMatrix) = insertion u r := by
  rw [signal, Matrix.mul_assoc, Matrix.mul_assoc, decode_lift, ← Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, decode_lift, select_product]

theorem lift_record [NeZero k] (G : Geometry k) (x : Target k) (i : Fin k) :
    G.liftMatrix *ᵥ (flat k).record x i = G.record x i := by
  funext e
  rcases x with ⟨a,c,j⟩
  fin_cases a <;> cases e <;>
    simp [record,liftMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Matrix.one_apply,left,right,recVec,flat,ket,eq_comm]

theorem lift_kraus [NeZero k] (G : Geometry k) (V : Basis k) (e : Private k) :
    G.kraus V e = ∑ i, G.liftMatrix e i • (flat k).kraus V i := by
  ext y x
  have h := (flat k).alter_apply V G.liftMatrix e y x
  rw [alter] at h
  simp only [Matrix.of_apply, lift_record] at h
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul, Matrix.mulVec,dotProduct,kraus,
    Matrix.of_apply] using h.symm

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
