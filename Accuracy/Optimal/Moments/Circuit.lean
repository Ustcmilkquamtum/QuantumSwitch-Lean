import Accuracy.Lower.Frame.Types
import QuantumSwitch.Haar.Columns

/-!
# Physical prefixes with isolated test records

The memory at a cut may contain quantum registers, immutable classical
histories, helper memories and all complementary outcomes. Each pair of
ordinary calls releases exactly one possible test record at its A site.
A missing record leaves a flag. The next step has no access to any
released record. No restriction on the live memory dimension is used.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Lower Lower.Frame Matrix

abbrev Release (k : ℕ) := Option (Record k)
abbrev Tape (k s : ℕ) := Fin s → Release k

structure Chain (k q : ℕ) where
  X : Fin (q+1) → Register
  start : X 0 → ℂ
  step : (s : Fin q) → Basis k → Matrix (Release k × X s.succ) (X s.castSucc) ℂ

namespace Chain

variable {k q : ℕ} (P : Chain k q)

abbrev Out (t : Fin (q+1)) := Tape k t.val × P.X t

def advance (s : Fin q) (V : Basis k) (u : P.Out s.castSucc → ℂ)
    (o : P.Out s.succ) : ℂ :=
  ∑ x : P.X s.castSucc,
    P.step s V (o.1 (Fin.last s.val),o.2) x * u (fun i => o.1 i.castSucc,x)

def state (V : Basis k) : (t : Fin (q+1)) → P.Out t → ℂ :=
  Fin.induction (motive := fun t => P.Out t → ℂ)
    (fun o => P.start o.2) (fun s => P.advance s V)

def run (V : Basis k) : Tape k q × P.X (Fin.last q) → ℂ := P.state V (Fin.last q)

@[simp] theorem state_zero (V : Basis k) (o : P.Out 0) :
    P.state V 0 o = P.start o.2 := rfl

theorem state_succ (V : Basis k) (s : Fin q) (o : P.Out s.succ) :
    P.state V s.succ o =
      ∑ x : P.X s.castSucc, P.step s V (o.1 (Fin.last s.val),o.2) x *
        P.state V s.castSucc (fun i => o.1 i.castSucc,x) := by
  unfold state
  rw [Fin.induction_succ]
  rfl

/-- A weighted, one-record flattening of a cut. -/
def lift (s : Fin q) (V : Basis k) :
    Matrix (P.Out s.succ) (P.Out s.castSucc) ℂ := by
  classical
  exact Matrix.of fun o p => if p.1 = (fun i => o.1 i.castSucc)
    then P.step s V (o.1 (Fin.last s.val),o.2) p.2 else 0

theorem state_mulVec (V : Basis k) (s : Fin q) :
    P.state V s.succ = P.lift s V *ᵥ P.state V s.castSucc := by
  classical
  funext o
  rw [state_succ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [lift, ite_mul, Finset.sum_ite_irrel]

/-- A scalar polynomial certificate for the dependence on a single frame. -/
def Polynomial (f : Basis k → ℂ) : Prop :=
  ∃ p : Haar.Poly (Data k) (Data k), ∀ V : Basis k,
    f V = MvPolynomial.eval (fun ij => V.val ij.1 ij.2) p

theorem Polynomial.const (z : ℂ) : Polynomial (k := k) (fun _ => z) :=
  ⟨MvPolynomial.C z, fun _ => by simp⟩

theorem Polynomial.entry (i j : Data k) :
    Polynomial (k := k) (fun V => V.val i j) :=
  ⟨MvPolynomial.X (i,j), fun _ => by simp⟩

theorem Polynomial.mul {f g : Basis k → ℂ} (hf : Polynomial f) (hg : Polynomial g) :
    Polynomial (fun V => f V * g V) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p*r,fun V => by simp only [map_mul,hp,hr]⟩

theorem Polynomial.sum {I : Type} (s : Finset I) {f : I → Basis k → ℂ}
    (h : ∀ i, Polynomial (f i)) :
    Polynomial (fun V => ∑ i ∈ s, f i V) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i, fun V => by rw [map_sum]; simp only [hp]⟩

def Holomorphic : Prop :=
  ∀ s y x, Polynomial (fun V => P.step s V y x)

theorem polynomial_state (h : P.Holomorphic) (t : Fin (q+1)) :
    ∀ y : P.Out t, Polynomial (fun V => P.state V t y) := by
  induction t using Fin.induction with
  | zero => exact fun y => Polynomial.const (P.start y.2)
  | succ s ih =>
    intro y
    simp only [state_succ]
    exact Polynomial.sum Finset.univ (fun x => (h s _ x).mul (ih _))

theorem polynomial_run (h : P.Holomorphic) (y : Tape k q × P.X (Fin.last q)) :
    Polynomial (fun V => P.run V y) := P.polynomial_state h (Fin.last q) y

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
