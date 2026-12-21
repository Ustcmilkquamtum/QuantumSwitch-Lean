import Accuracy.Optimal.Moderate.Reversal
import Accuracy.Optimal.Moderate.Deferred

/-! # Coordinates of the external Bell contractions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {A : Type} {t s : Fin n} {C : Protocol k n}
  {M : Machine k n} {D : Fin n → Geometry k}


abbrev Residue (C : Protocol k n) :=
  (Fin n → Private k) × C.env × Bit × Fin 3 × Bit

def pin (i o : Fin k) (v : State C) : Residue C → ℂ :=
  fun z => v (i,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,o)

theorem observe_pin (u v : State C) (p q : Pair k) :
    observe (unitEntry p) (unitEntry q) u v =
      overlap (pin p.1 q.1 u) (pin p.2 q.2 v) := by
  have hs (i : Fin k) (h : Fin n → Private k) (z : C.env)
      (b : Bit) (t : Fin 3) (c : Bit) (o : Fin k) :
      endOut C (unitEntry q) (refMap C (Private k) (unitEntry p) v) (i,h,z,b,t,c,o) =
      if p.1 = i ∧ q.1 = o then v (p.2,h,z,b,t,c,q.2) else 0 := by
    rw [endOut_apply]
    simp [unitEntry,Prod.ext_iff,refMap,ite_and,ite_mul]
  simp [observe,overlap,Fintype.sum_prod_type,hs,pin,ite_and,mul_ite]

theorem exchange_pin (u v : State C) (m l : Pair k) :
    overlap (pin m.1 l.1 u) (pin l.2 m.2 v) =
      observe (unitEntry m) (unitEntry l) u (exchange C v) := by
  rw [observe_pin]
  rfl

variable [NeZero k]

def twoRead (D : Fin n → Geometry k) (t s : Fin n) (x y : Pair k) (v : State C) :=
  resolve C t (D t) 0 x (resolve C s (D s) 1 y v)

def joinEntry (D : Fin n → Geometry k) (t s : Fin n)
    (i x o : Fin k) (v : State C) :=
  pin i o (twoRead D t s (i,x) (x,o) v)

def contraction (D : Fin n → Geometry k) (t s : Fin n) (v : State C) :=
  (bell k)^3 • ∑ i, ∑ x, ∑ o, joinEntry D t s i x o v

theorem contraction_pair (D : Fin n → Geometry k) (t s t' s' : Fin n) (u v : State C) :
    overlap (contraction D t s u) (contraction D t' s' v) =
      ((k : ℂ)⁻¹)^3 * ∑ i, ∑ x, ∑ o, ∑ j, ∑ y, ∑ a,
      overlap (joinEntry D t s i x o u) (joinEntry D t' s' j y a v) := by
  simp only [contraction,overlap_smul_left,overlap_smul_right,map_pow,conj_bell,
    ← mul_assoc,← mul_pow,bell_sq]
  simp only [overlap_sum_left]
  simp only [overlap_sum_right]


end QuantumSwitch.Accuracy.Optimal.Moderate
