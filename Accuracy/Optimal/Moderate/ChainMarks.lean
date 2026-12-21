import Accuracy.Optimal.Moderate.Tape

/-! # Alternating products of the marked block matrices -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {C : Protocol k n} {t s : Fin n}
  {X Y : Finset (Fin n)} {A B : Location k n}


abbrev Readings (k n : ℕ) := Pair k → Pair k → Tape k n → ℂ

def growLeft (b : Bool) := if b then plusA else minusB

def growRight (b : Bool) := if b then minusA else plusB

def markPath (k : ℕ) (X Y : Finset (Fin n)) : List Bool → BlockOp k n
  | [] => plusA.block X Y
  | b::w => (growLeft b).block X Y * ((growRight b).block X Y * markPath k X Y w)

def closeScale (k : ℕ) (w : List Bool) : ℂ := ((k : ℂ)⁻¹)^(2*w.length+3)
def openScale (k : ℕ) (w : List Bool) : ℂ := ((k : ℂ)⁻¹)^(2*w.length+2)

def term (X Y : Finset (Fin n)) (w : List Bool) (F : Readings k n)
    (m l u r : Pair k) : ℂ :=
  plusB.block X Y u r (markPath k X Y w l m (F m u)) (emptyTape k n)

def closeForm (X Y : Finset (Fin n)) (w : List Bool) (F : Readings k n) :=
  closeScale k w * ∑ m, ∑ l, ∑ u, term X Y w F m l u l

def openForm (X Y : Finset (Fin n)) (w : List Bool) (U : Pair k → ℂ) (F : Readings k n) :=
  openScale k w * ∑ m, ∑ l, ∑ u, ∑ r, U l * conj (U r) * term X Y w F m l u r

theorem term_initial (hd : Disjoint X Y) (F : Readings k n) (m l u r : Pair k) :
    term X Y [] F m l u r = ∑ t ∈ X, ∑ s ∈ Y,
      F m u (update (update (emptyTape k n) s (some (plusB.entry u r))) t
        (some (plusA.entry l m))) := by
  have ha : plusA.slots X Y = X := rfl
  have hb : plusB.slots X Y = Y := rfl
  simp only [term,markPath,Letter.block,Matrix.of_apply,ha,hb,
    LinearMap.sum_apply,Finset.sum_apply,stamp_apply,emptyTape,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
  have h : t ≠ s := fun e => Finset.disjoint_left.mp hd ht (e ▸ hs)
  rw [update_of_ne h]
  rfl

theorem close_initial (hd : Disjoint X Y) (F : Readings k n) :
    closeForm X Y [] F = ∑ t ∈ X, ∑ s ∈ Y,
      ((k:ℂ)⁻¹)^3 * ∑ m, ∑ l, ∑ u,
      F m u (update (update (emptyTape k n) s (some (plusB.entry u l))) t
        (some (plusA.entry l m))) := by
  simp only [closeForm,term_initial hd,closeScale,List.length_nil,mul_zero,zero_add,
    ← Finset.mul_sum]
  apply congrArg (((k:ℂ)⁻¹)^3 * ·)
  have aux {L : Type} [Fintype L] (f : L → Fin n → Fin n → ℂ) :
      (∑ l, ∑ t ∈ X, ∑ s ∈ Y, f l t s) = ∑ t ∈ X, ∑ s ∈ Y, ∑ l, f l t s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [aux]


end QuantumSwitch.Accuracy.Optimal.Moderate
