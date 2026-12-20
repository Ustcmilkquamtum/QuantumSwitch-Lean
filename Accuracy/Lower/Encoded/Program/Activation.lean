import Accuracy.Lower.Encoded.Program.Single
import Accuracy.Lower.Encoded.Program.Bilinearity
import Accuracy.Lower.Encoded.Program.Purification

/-!
# Selection of a Kraus pair with all unused systems retained
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {k m : ℕ}

omit [Nonempty T] in
theorem basic_insert (i : Tag T m) (u : ListReg T m → ℂ) (x y : T) :
    (basic T m i * ProgrammedSwitch.insert T u) y x =
      u (Port.fill i.1 (x,y) i.2) := by
  rw [insert_column,Matrix.sum_apply,Finset.sum_eq_single (Port.fill i.1 (x,y) i.2)]
  · simp [entry,basic]
  · intro w _ hw
    have h : ¬ (w i.1 = (x,y) ∧ restrict (T × T) i.1 w = i.2) := by
      rintro ⟨h₀,h₁⟩
      exact hw (by rw [← h₀,← h₁,Port.fill_restrict])
    simp [entry,basic,h]
  · simp

omit [Nonempty T] in
theorem basic_choi (A : Channel T T) (i : Tag T m) (h : ListReg T m) :
    basic T m i * ProgrammedSwitch.insert T ((programCols m A).col h) =
      gain A i h • A.kraus (h i.1) := by
  ext x y
  rw [basic_insert,Matrix.col_apply,programCols_fill,Matrix.smul_apply]
  rfl

abbrev Record (k m : ℕ) := Tag (Fin k) m × Tag (Fin k) m

def attempt (k m : ℕ) (τ : Probability) (p : Record k m) :
    Matrix (View k) (View k × Programs k m) ℂ :=
  ((k : ℂ) / m) • controlled (basic (Fin k) m) τ p

theorem attempt_choi [NeZero k] (A B : Channel (Fin k) (Fin k)) (τ : Probability)
    (p : Record k m) (h : Programs k m) :
    attempt k m τ p *
      ProgrammedSwitch.insert (View k) ((programCols m A ⊗ₖ programCols m B).col h) =
      (((k : ℂ) / m) * (gain A p.1 h.1 * gain B p.2 h.2)) •
        success τ (A.kraus (h.1 p.1.1)) (B.kraus (h.2 p.2.1)) := by
  rw [attempt,Matrix.smul_mul]
  have he : (programCols m A ⊗ₖ programCols m B).col h =
      fun w => (programCols m A).col h.1 w.1 * (programCols m B).col h.2 w.2 := rfl
  rw [he,controlled_insert,basic_choi,basic_choi,success_scale,smul_smul]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
