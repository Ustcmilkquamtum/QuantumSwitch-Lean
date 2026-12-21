import Accuracy.Optimal.Shared.Auxiliary.Events

/-! # A single readout for all test matrices and all multiplicities -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Moments Lower Lower.Frame

variable {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]

/-- Both moment identities use the same normalized measure. -/
structure Exact (R : WordAct T X) (F : (T × T → ℂ) → CMatrix X) : Prop extends Readout F where
  linear : ∀ H : CMatrix T, test F (fun K => (H*K).trace) =
    R.gen H + (Fintype.card T * H.trace) • (1 : CMatrix X)
  laplace : ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
    test F (fun K => Complex.exp (H*K).trace) =
      ((1-H).det⁻¹)^Fintype.card T • R.act (1-H)⁻¹

theorem exact_test {R : WordAct T X} {F : (T × T → ℂ) → CMatrix X}
    (h : Law R F) : Exact R F :=
  ⟨readout h,fun H => (first_linear h H).mean,fun _ hh hn => (transform h hh hn).mean⟩

theorem collective (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) :
    ∃ F : (T × T → ℂ) → CMatrix (Words n T), Readout F ∧
      (∀ H : CMatrix T, test F (fun K => (H*K).trace) =
        (∑ s : Fin n, atSite s H) + (Fintype.card T * H.trace) • (1 : CMatrix (Words n T))) ∧
      ∀ H : CMatrix T, H.IsHermitian → ‖H‖ < 1 →
        test F (fun K => Complex.exp (H*K).trace) =
          ((1-H).det⁻¹)^Fintype.card T • wordPower n (1-H)⁻¹ := by
  have e := exact_test (homogeneous_law T n)
  exact ⟨collectiveEffect n,e.toReadout,e.linear,e.laplace⟩

theorem layers (L : Layers) (T : Type) [Fintype T] [DecidableEq T] :
    Exact (L.rep T) L.measureEffect := exact_test (L.law T)

/-- Compress to a summand given by any isometric intertwiner. -/
theorem summand (L : Layers) (R : WordAct T X) (B : Matrix (L.Space T) X ℂ)
    (hb : Bᴴ * B = 1) (hm : ∀ A, B * R.act A = L.action A * B) :
    Exact R (fun x => Bᴴ * L.measureEffect x * B) := by
  have h := Law.restrict (R:=R) (Y:=fun _ : Unit => L.Space T)
    (fun _ => L.law T) (fun _ => B) (by simpa using hb) (fun _ => hm)
  simpa using exact_test h

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
