import Accuracy.Optimal.Program.Eligible

/-! # An adaptive step tested against every observable on the retained helpers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R : ℕ} [NeZero k] {g : Bit} {w : Fin k → ℂ} {ρ : ℝ}
open Precision.Program
variable (H : Bank k 0)

abbrev Functional (k R : ℕ) := BankValue k 0 R → ℝ

/-- Equality of the two functionals is tested on arbitrary matrices V.
At a history, trace over all spectators by summing the coordinate vectors.
Neither the isometry of the free memory nor the orthogonal flags need be
chosen in a basis fixed across histories. The next step may mix these
summands again. The classical record of a retirement is retained. -/
inductive Step (k R : ℕ) [NeZero k] (ρ : ℝ) (F : CMatrix (Data k)) :
    Functional k R → Functional k R → Prop
  | empty : Step k R ρ F 0 0
  | skip (H : Bank k 0) (x : H.bundle R → ℂ) :
      Step k R ρ F (fun V => energy (V H) x) (fun V => energy (V H) x)
  | raw (H : Bank k 0) (j : Bit) (x : Fin k × H.bundle R → ℂ) :
      Step k R ρ F (fun V => energy ((1 : CMatrix (Fin k)) ⊗ₖ V H) x)
        (fun V => energy (actual H j V) x)
  | call (H : Bank k 0) (x : Data k × H.bundle R → ℂ) :
      Step k R ρ F (fun V => energy (ordinary H (V H)) x)
        (fun V => energy (eligible H ρ F V) x)
  | join {a b c d : Functional k R} :
      Step k R ρ F a b → Step k R ρ F c d → Step k R ρ F (a+c) (b+d)

theorem Step.local_bound {a b : Functional k R}
    (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (U : Basis k)
    (h : Step k R ρ (U.val * groupShift g w (rate ρ)) a b) :
    b (value R g w) ≤ a (value R g w) := by
  induction h with
  | empty => exact le_rfl
  | skip => exact le_rfl
  | raw H j x => exact energy_mono (actual_le H hr hw g j) x
  | call H x => exact energy_mono (eligible_le H hr hw g hp hl U) x
  | join _ _ ih jh => exact add_le_add ih jh

inductive Reach (k R : ℕ) [NeZero k] (ρ : ℝ) (F : CMatrix (Data k)) :
    ℕ → Functional k R → Prop
  | start (I : Register) (y : I → (Bank.origin k 0).bundle R → ℂ)
      (hy : ∑ i, weight (y i) ≤ 1) :
      Reach k R ρ F 0 (fun V => ∑ i, energy (V (Bank.origin k 0)) (y i))
  | next {n : ℕ} {a b : Functional k R} :
      Reach k R ρ F n a → Step k R ρ F a b → Reach k R ρ F (n+1) b

theorem scalar_form {X : Type} [Fintype X] [DecidableEq X] (s : ℝ) (x : X → ℂ) :
    energy (s • 1) x = s * weight x := by
  rw [energy,Matrix.smul_mulVec,Matrix.one_mulVec,← Complex.coe_smul s,
    overlap_smul_right,overlap_self,Complex.re_ofReal_mul,Complex.ofReal_re]

end QuantumSwitch.Accuracy.Optimal.Program
