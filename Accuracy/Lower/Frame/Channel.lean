import Accuracy.Lower.Frame.Columns

/-!
# Physical frame channels and zero record transfers

The two active input stages have different visible output sectors.
Within either stage, the diagonal colour block of the private Gram
matrix is the identity. The reset contributes an independent flag.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k : ℕ}

namespace Geometry

set_option maxHeartbeats 600000 in
theorem kraus_isometry [NeZero k] (G : Geometry k) (V : Basis k) :
    ∑ e, (G.kraus V e)ᴴ * G.kraus V e = 1 := by
  ext ⟨s,c,x⟩ ⟨t,d,y⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, kraus_pair, Matrix.one_apply]
  fin_cases s <;> fin_cases t <;>
    simp [display, record, ite_and]
  all_goals
    by_cases hc : c = d
    · subst d
      by_cases h : x = y <;> simp [h, rec_same, NeZero.ne k]
    · simp [hc]

def channel [NeZero k] (G : Geometry k) (V : Basis k) : Channel (Target k) (Target k) where
  map := MatrixMap.ofKraus (G.kraus V)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using G.kraus_isometry V
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

/-- A record transfer supported on the active branch. -/
def mark (G : Geometry k) (D : CMatrix (Pair k)) : CMatrix (Private k) :=
  Matrix.of fun u v =>
    match u,v with
    | .inl a, .inl b => G.transfer D a b
    | _,_ => 0

@[simp] theorem mark_left (G : Geometry k) (D : CMatrix (Pair k)) (v : Record k → ℂ) :
    G.mark D *ᵥ left v = left (G.transfer D *ᵥ v) := by
  funext e
  cases e <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, left, mark]

@[simp] theorem mark_right (G : Geometry k) (D : CMatrix (Pair k)) (v : Record k → ℂ) :
    G.mark D *ᵥ right v = 0 := by
  funext e
  cases e <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, right, mark]

theorem transfer_pair (G : Geometry k) (D : CMatrix (Pair k)) (c d : Bit)
    (x y i j : Fin k) :
    overlap (G.recVec c x i) (G.transfer D *ᵥ G.recVec d y j) =
      if c = 0 ∧ d = 1 then D (x,i) (y,j) else 0 := by
  have he := congrArg (fun A => A (c,x,i) (d,y,j)) (G.transfer_cancel D)
  rw [Matrix.mul_assoc] at he
  simpa [overlap, Matrix.mulVec, dotProduct, recVec, Matrix.mul_apply, shift] using he

end Geometry

/-- Act on just the private Kraus label. -/
def alter (D : CMatrix (Private k)) (A : Oracle k) : Oracle k :=
  fun e => Matrix.of fun y u => (D *ᵥ (fun i => A i y u)) e

namespace Geometry

theorem alter_apply (G : Geometry k) (V : Basis k) (D : CMatrix (Private k))
    (e : Private k) (y u : Target k) :
    alter D (G.kraus V) e y u =
      bell k * ∑ i, display V u i y * (D *ᵥ G.record u i) e := by
  simp only [alter, Matrix.of_apply, Matrix.mulVec, dotProduct, kraus, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem alter_pair (G : Geometry k) (V : Basis k) (D : CMatrix (Private k))
    (u v : Target k) :
    (∑ e, ∑ y, conj (G.kraus V e y u) * alter D (G.kraus V) e y v) =
      (k : ℂ)⁻¹ * ∑ i, ∑ j, overlap (display V u i) (display V v j) *
        overlap (G.record u i) (D *ᵥ G.record v j) := by
  simp only [alter_apply]
  change (∑ e, ∑ y, conj (bell k * ∑ i, display V u i y * G.record u i e) *
    (bell k * ∑ j, display V v j y * (D *ᵥ G.record v j) e)) = _
  rw [tensor_pair (bell k) (display V u) (display V v) (G.record u)
    (fun j => D *ᵥ G.record v j), conj_bell, bell_sq]

set_option maxHeartbeats 600000 in
theorem mark_zero (G : Geometry k) (V : Basis k) (D : CMatrix (Pair k)) :
    ∑ e, (G.kraus V e)ᴴ * alter (G.mark D) (G.kraus V) e = 0 := by
  ext ⟨s,c,x⟩ ⟨t,d,y⟩
  have hz (v : Private k → ℂ) : overlap v 0 = 0 := by simp [overlap]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, alter_pair, Matrix.zero_apply]
  fin_cases s <;> fin_cases t <;>
    simp [display, record, transfer_pair, hz]
  all_goals fin_cases c <;> fin_cases d <;> simp

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
