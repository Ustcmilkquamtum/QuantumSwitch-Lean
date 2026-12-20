import Accuracy.Lower.Frame.Polarization
import QuantumSwitch.Circuits.Schedule

/-!
# Four enabled sectors for the rare-activation bound

Each visible label contains the set of enabled channels and a two-bit
announcement. The private index stores whether the call was active.
The operations within the active and inactive alternatives are two
separately trace-preserving families on the data.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open scoped ComplexConjugate

abbrev Mask := Bool × Bool
abbrev Label := Mask × Mask
abbrev Address := Bit × Label
abbrev Code (k : ℕ) := Label × Fin k
abbrev View (k : ℕ) := Bit × Code k
abbrev Wire (k : ℕ) := Register.of (Code k)
abbrev Protocol (k n : ℕ) := Comb (Wire k) (Wire k).controlled (Wire k).controlled n

def neither : Mask := (false,false)
def onlyA : Mask := (true,false)
def onlyB : Mask := (false,true)
def both : Mask := (true,true)

def allows (S J : Mask) : Prop := (J.1 = true → S.1 = true) ∧ (J.2 = true → S.2 = true)

instance (S J : Mask) : Decidable (allows S J) := by unfold allows; infer_instance

def enabled (l : Bit) (S : Mask) := if l = 0 then S.1 else S.2

def mark (l : Bit) (u : Bool) : Mask := if l = 0 then (u,false) else (false,u)

def flips (J : Mask) (L : Label) : Label :=
  (L.1,(Bool.xor L.2.1 J.1,Bool.xor L.2.2 J.2))

theorem flips_injective (J : Mask) : Function.Injective (flips J) := by
  have he : Function.LeftInverse (flips J) (flips J) := by
    rintro ⟨S,x,y⟩
    rcases J with ⟨a,b⟩
    cases x <;> cases y <;> cases a <;> cases b <;> rfl
  exact he.injective

theorem flips_AB (S : Mask) (a b : Bool) :
    flips (mark 1 b) (flips (mark 0 a) (S,neither)) = (S,(a,b)) := by
  cases a <;> cases b <;> rfl

theorem flips_BA (S : Mask) (a b : Bool) :
    flips (mark 0 a) (flips (mark 1 b) (S,neither)) = (S,(a,b)) := by
  cases a <;> cases b <;> rfl

structure Probability where
  p : ℝ
  nonneg : 0 ≤ p
  le_one : p ≤ 1

namespace Probability

variable (P : Probability)

def a := Real.sqrt (1-P.p)
def root := Real.sqrt P.p

theorem a_nonneg : 0 ≤ P.a := Real.sqrt_nonneg _
theorem root_nonneg : 0 ≤ P.root := Real.sqrt_nonneg _
theorem a_sq : P.a^2 = 1-P.p := Real.sq_sqrt (sub_nonneg.mpr P.le_one)
theorem root_sq : P.root^2 = P.p := Real.sq_sqrt P.nonneg

theorem a_le : P.a ≤ 1 := by nlinarith only [P.a_sq,P.nonneg]
theorem root_le : P.root ≤ 1 := by nlinarith only [P.root_sq,P.le_one]

def amplitude (s u : Bool) : ℝ :=
  if s then (if u then P.root else P.a) else (if u then 0 else 1)

theorem amplitude_sum (s : Bool) :
    P.amplitude s false ^ 2 + P.amplitude s true ^ 2 = 1 := by
  cases s <;> simp [amplitude,a_sq,root_sq]

def coefficient (S J : Mask) : ℝ := P.amplitude S.1 J.1 * P.amplitude S.2 J.2

def attenuation (S J : Mask) : ℝ :=
  (if S.1 && !J.1 then P.a else 1) * (if S.2 && !J.2 then P.a else 1)

theorem attenuation_range (S J : Mask) : P.attenuation S J ∈ Set.Icc (0:ℝ) 1 := by
  have ha (b : Bool) : (if b then P.a else 1) ∈ Set.Icc (0:ℝ) 1 := by
    cases b
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨P.a_nonneg,P.a_le⟩
  exact ⟨mul_nonneg (ha _).1 (ha _).1,(mul_le_of_le_one_left (ha _).1 (ha _).2).trans (ha _).2⟩

theorem coefficient_allowed {S J : Mask} (h : allows S J) :
    P.coefficient S J = P.attenuation S J * P.coefficient J J := by
  rcases S with ⟨x,y⟩
  rcases J with ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [allows,coefficient,attenuation,amplitude,mul_comm] at *

theorem coefficient_forbidden {S J : Mask} (h : ¬allows S J) :
    P.coefficient S J = 0 := by
  rcases S with ⟨x,y⟩
  rcases J with ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> simp [allows,coefficient,amplitude] at *

theorem coefficient_both : P.coefficient both both = P.p := by
  change P.root * P.root = P.p
  exact (sq _).symm.trans P.root_sq

end Probability

structure Branches (k : ℕ) (E : Type) [Fintype E] where
  active : E → Bool
  op : E → CMatrix (Fin k)
  iso : ∀ z : Bool, (∑ e, if active e = z then (op e)ᴴ * op e else 0) = 1

variable {k : ℕ}

def gate (P : Probability) (l : Bit) (u : Bool) (A : CMatrix (Fin k)) :
    CMatrix (Code k) :=
  Matrix.of fun y x => if flips (mark l u) x.1 = y.1
    then (P.amplitude (enabled l x.1.1) u : ℂ) * A y.2 x.2 else 0

def Branches.kraus {E : Type} [Fintype E] (A : Branches k E) (P : Probability) (l : Bit)
    (e : E) : CMatrix (Code k) :=
  gate P l (A.active e) (A.op e)

end QuantumSwitch.Accuracy.Lower.Rare
