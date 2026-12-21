import Accuracy.Optimal.Precision.History
import Accuracy.Optimal.Precision.Calibration
import Accuracy.Lower.Frame.VisibleError

/-!
# Removing the square root from every private gram product
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 720000

variable {n : ℕ}

theorem effective_adjoint (A : CMatrix (Record k)) :
    (effective (K := K) A)ᴴ = effective Aᴴ := by
  ext ⟨a,e|e⟩ ⟨b,f|f⟩ <;> simp [effective,eq_comm,apply_ite (starRingEnd ℂ)]

theorem effective_mul (A B : CMatrix (Record k)) :
    effective (K := K) A * effective B = effective (A * B) := by
  ext ⟨a,e|e⟩ ⟨b,f|f⟩ <;>
    simp [effective,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,ite_mul,
      mul_ite,Finset.sum_ite_irrel]

def filters (G : Geometry k) : Factors k K n := fun t =>
  if t.val % 2 = 0 then effective G.L else 1

def moments (Z : CMatrix (Pair k)) : Factors k K n := fun t =>
  if t.val % 2 = 0 then effective (rawMetric (reshuffle Z)) else 1

def relief (p r : Pair k) : CMatrix (Env k K) := effective (move 0 1 (unit p r))

def adjust (G : Geometry k) (p r : Pair k) : CMatrix (Env k K) :=
  effective (G.Rᴴ * move 0 1 (unit p r) * G.R)

theorem filter_gram (G : Geometry k) :
    (fun t : Fin n => (filters (K := K) G t)ᴴ * filters G t) = moments (metric G) := by
  funext t
  unfold filters moments
  split
  · rw [effective_adjoint,effective_mul,G.gram_raw]
    rfl
  · simp

theorem filter_adjust (G : Geometry k) (p r : Pair k) (s : Fin n) (h : s.val % 2 = 0) :
    (filters (K := K) G s)ᴴ * (adjust G p r * filters G s) = relief p r := by
  rw [filters,ite_eq_left h,effective_adjoint,adjust,effective_mul,effective_mul,← Matrix.mul_assoc]
  exact congrArg effective (G.transfer_cancel (unit p r))

variable [NeZero k] [NeZero K]

omit [NeZero K] in
theorem rotate_flat (G : Geometry k) (U : Face k) (c : Bit) (p : Pair k) :
    G.L *ᵥ rotated (Geometry.flat k) U c p = rotated G U c p := by
  have he (r : Pair k) :
      G.L *ᵥ (Geometry.flat k).recVec c r.1 r.2 = G.recVec c r.1 r.2 := by
    funext i
    simp [Matrix.mulVec,dotProduct,Geometry.recVec,Geometry.flat,Matrix.one_apply,mul_ite]
  simp only [rotated, Matrix.mulVec_sum, Matrix.mulVec_smul,he]

omit [NeZero K] in
theorem core_flat (G : Geometry k) (O : Angles k K) (V : Basis k) :
    alter G.L (coreA (Geometry.flat k) O V) = coreA G O V := by
  have he : after G.L (payloadA (Geometry.flat k) O) = payloadA G O :=
    funext fun _ => funext fun _ => rotate_flat G _ _ _
  funext e
  cases e with
  | inl i => rw [alter_A,he]; rfl
  | inr _ => rfl

theorem grid_flat (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    (fun t : Fin n => changeRecord (T := Device k K) (filters G t)
      (fills (Geometry.flat k) O F t)) = fills G O F := by
  funext t
  unfold filters fills
  split
  · rw [boxA,alter_install,core_flat]
    rfl
  · exact change_one _

end QuantumSwitch.Accuracy.Optimal.Precision
