import Accuracy.Optimal.Precision.RouteCross

/-!
# The isolated tape contains only the selected coherent primary test
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 32768

theorem silent_absent {X Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y X ℂ)
    (r : Record k) (y : Y) (x : X) :
    silentOutput k A (some r,y) x = 0 := by
  simp [silentOutput,Matrix.mul_apply,blank,BasisMap.send]

theorem primary_entry {M : Register} (A : CMatrix (Record k)) (chosen : Bool)
    (r v : Record k) (z : Raw k) (m n : M) :
    primaryTest M A chosen (some r,z,n) (.inl v,m) =
      (if chosen ∧ z = .inr () ∧ n = m then A r v else 0) := by
  cases chosen <;>
    simp [primaryTest,carry,Iso.perm,Matrix.one_apply,shutter,BasisMap.send,
      routeTest, Matrix.mul_apply,keepRaw,ite_and,ite_mul,mul_ite,Finset.sum_ite_irrel]
  split_ifs <;> rfl

def Signal (K : ℕ) (G : Geometry k) (B : Record k → Record k → ℂ) : Prop :=
  ∃ (C : Fin K → CMatrix (Pair k)) (a : Tag K) (δ : ℂ), ∀ u v, B u v = testA G C a δ u v

theorem signal_zero [NeZero K] (G : Geometry k) : Signal K G (fun _ _ => 0) := by
  exact ⟨fun _ => 0,(0,0),0,fun u v => by simp [testA]⟩

def Routing.Emits {D : Bank k K} {R : ℕ} (F : Routing D R) (G : Geometry k) : Prop :=
  ∀ (x : F.label) (m : D.bundle R) (n : F.junk x × (F.next x).bundle R),
    Signal K G (fun u v => F.action x (some u,n) (.inl v,m))

theorem silent_signal [NeZero K] {X Y : Type} [Fintype Y] [DecidableEq Y]
    (G : Geometry k) (A : Matrix Y (Raw k × X) ℂ) (m : X) (n : Y) :
    Signal K G (fun u v => silentOutput k A (some u,n) (.inl v,m)) := by
  simp only [silent_absent]
  exact signal_zero G

namespace Setting

variable [NeZero k] [NeZero K] {q R : ℕ} (S : Setting k K q R)
  (D : Bank k K) (h : D.charge R q q)

theorem emits (pick : Tag K → Bool) : (S.routeA D h pick).Emits S.G := by
  intro x m n
  change TicketA D R at x
  rcases x with _|⟨a,_|⟨r,c,o⟩⟩
  · exact silent_signal S.G _ _ _
  · change Raw k × D.bundle R at n
    rcases n with ⟨z,t⟩
    change Signal K S.G (fun u v => primaryTest (D.bundle R) (S.matrix D h (primary a))
      (pick a) (some u,z,t) (.inl v,m))
    simp only [primary_entry (M := D.bundle R)]
    by_cases hh : pick a ∧ z = .inr () ∧ t = m
    · simp only [ite_eq_left hh]
      exact ⟨(S.plan D h).C, a,ampA K S.B,fun _ _ => rfl⟩
    · simp only [ite_eq_right hh]
      exact signal_zero _
  · exact silent_signal S.G _ _ _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
