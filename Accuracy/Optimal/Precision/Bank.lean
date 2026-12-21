import Accuracy.Optimal.Precision.JointEst

/-!
# The family of A and B helper memories

There are four cells per orientation on A. On B two independent cells
consume the raw X helper in the two groups, and one cell handles the
shared Y projection. Only a submission at a given cell updates it.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker
set_option synthInstance.maxSize 2048

variable {R : ℕ}

abbrev Key (K : ℕ) := Cell K ⊕ Option Bit
abbrev Bank (k K : ℕ) := Key K → Pool k

def aKey (a : Tag K) (c b : Bit) : Key K := .inl (key a c b)
def bx (K : ℕ) (c : Bit) : Key K := .inr (some c)
def byKey (K : ℕ) : Key K := .inr none

def shrinks : Key K → Bool
  | .inl _ => true
  | .inr none => true
  | .inr (some _) => false

def cellSpace (R : ℕ) (i : Key K) (P : Pool k) : Register := P.space R (shrinks i)

namespace Bank

variable (D : Bank k K)

def origin (k K : ℕ) : Bank k K := fun _ => Pool.empty k

abbrev bundle (R : ℕ) := Register.of (Joint.All (Joint.rooms (cellSpace R) D))

def charge (R : ℕ) (m n : ℕ) : Prop :=
  (∀ i, (D (.inl i)).cost R ≤ m) ∧ (∀ i, (D (.inr i)).cost R ≤ n)

theorem origin_charge (k K R : ℕ) : charge (origin k K) R 0 0 := by
  simp [charge,origin,Pool.cost,Pool.empty, Survivor.all]

theorem start (k K R : ℕ) : Nonempty (bundle (origin k K) R) :=
  ⟨fun i => Classical.choice (Pool.empty_space k R (shrinks i))⟩

abbrev Cost (k K R : ℕ) := (i : Key K) → (P : Pool k) → CMatrix (cellSpace R i P)

def potential (V : Cost k K R) : CMatrix (D.bundle R) :=
  Joint.allForm (cellSpace R) D V

theorem potential_lower {V : Cost k K R} (h : ∀ i, 1 ≤ V i (D i)) :
    1 ≤ D.potential V := Joint.lower h

theorem potential_upper {V : Cost k K R} (ha : ∀ i, 0 ≤ V i (D i))
    (c : Key K → ℝ) (h : ∀ i, V i (D i) ≤ c i • (1 : CMatrix (cellSpace R i (D i)))) :
    D.potential V ≤ (∏ i, c i) • (1 : CMatrix (D.bundle R)) :=
  Joint.upper ha c h

variable [NeZero k]

abbrev Outcome (R : ℕ) (i : Key K) := (D i).Outcome R

abbrev change (i : Key K) (o : D.Outcome R i) : Bank k K :=
  Function.update D i ((D i).next o)

@[simp] theorem change_here (i : Key K) (o : D.Outcome R i) :
    D.change i o i = (D i).next o := Function.update_self _ _ _

theorem change_elsewhere (i : Key K) (o : D.Outcome R i) {j : Key K} (h : j ≠ i) :
    D.change i o j = D j := Function.update_of_ne h _ _

theorem change_charge_A {m n : ℕ} (h : D.charge R m n) (i : Cell K)
    (o : D.Outcome R (.inl i)) :
    (D.change (.inl i) o).charge R (m+1) n := by
  constructor
  · intro j
    by_cases he : i = j
    · subst j
      rw [change_here,Pool.next_cost]
      exact Nat.succ_le_succ (h.1 _)
    · rw [change_elsewhere D _ _ (by simp [Ne.symm he])]
      exact Nat.le_succ_of_le (h.1 _)
  · intro j
    rw [change_elsewhere D _ _ (by simp)]
    exact h.2 _

theorem change_charge_B {m n : ℕ} (h : D.charge R m n) (i : Option Bit)
    (o : D.Outcome R (.inr i)) :
    (D.change (.inr i) o).charge R m (n+1) := by
  constructor
  · intro j
    rw [change_elsewhere D _ _ (by simp)]
    exact h.1 _
  · intro j
    by_cases he : i = j
    · subst j
      rw [change_here,Pool.next_cost]
      exact Nat.succ_le_succ (h.2 _)
    · rw [change_elsewhere D _ _ (by simp [Ne.symm he])]
      exact Nat.le_succ_of_le (h.2 _)

def submit (i : Key K) (o : D.Outcome R i) :
    Matrix ((D.change i o).bundle R) (Fin k × D.bundle R) ℂ :=
  Joint.localMap (cellSpace R) D i _ ((D i).submit (shrinks i) o)

theorem submit_complete (hr : 0 < R) (i : Key K) :
    ∑ o : D.Outcome R i, (D.submit i o)ᴴ * D.submit i o =
      (D i).active (shrinks i) ⊗ₖ (1 : CMatrix (D.bundle R)) :=
  Joint.local_complete (cellSpace R) D i ((D i).next (R := R)) ((D i).submit (shrinks i))
    ((D i).submit_complete hr _)

theorem submit_eq (i : Key K) (V : Cost k K R) (A : CMatrix (Fin k))
    (h : ∑ o : D.Outcome R i, Iso.back ((D i).submit (shrinks i) o) (V i ((D i).next o)) =
      A ⊗ₖ V i (D i)) :
    ∑ o : D.Outcome R i, Iso.back (D.submit i o) ((D.change i o).potential V) =
      A ⊗ₖ D.potential V :=
  Joint.local_eq (cellSpace R) D V i ((D i).next (R := R)) ((D i).submit (shrinks i)) h

theorem submit_le (i : Key K) (V : Cost k K R) (A : CMatrix (Fin k)) (f : D.Outcome R i → ℝ)
    (hp : ∀ j, 0 ≤ V j (D j))
    (h : ∑ o : D.Outcome R i, f o • Iso.back ((D i).submit (shrinks i) o) (V i ((D i).next o)) ≤
      A ⊗ₖ V i (D i)) :
    ∑ o : D.Outcome R i, f o • Iso.back (D.submit i o) ((D.change i o).potential V) ≤
      A ⊗ₖ D.potential V :=
  Joint.local_le (cellSpace R) D V i ((D i).next (R := R)) ((D i).submit (shrinks i)) f hp h

end Bank

end QuantumSwitch.Accuracy.Optimal.Precision
