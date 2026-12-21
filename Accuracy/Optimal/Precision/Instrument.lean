import Accuracy.Optimal.Precision.Calibration
import Accuracy.Optimal.Precision.Dilation
import Accuracy.Optimal.Precision.Endpoint
import Accuracy.Optimal.Precision.Memory
import Accuracy.Optimal.Shared.CalibrationSpec

/-!
# The two local private instruments

For each ordered tag A has one primary test, two matching helper
branches and two raw helper branches. B uses a separate raw X helper,
and the same Y projection on its other two branches. The success
weights are absolute once K and the calibration bound are fixed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped Kronecker
open Shared

abbrev AChoice (K : ℕ) := Tag K × Option (Bit × Bit)
abbrev BChoice := Option Bit

/-- The two helper flags are raw versus primary, and X versus Y. -/
def helper (a : Tag K) (raw b : Bit) : AChoice K := (a, some (raw,b))

def primary (a : Tag K) : AChoice K := (a,none)

def ampA (K : ℕ) (B : ℝ) : ℂ := bell (5*K^2) / (2*B)

theorem ampA_sq (K : ℕ) (B : ℝ) :
    ‖ampA K B‖^2 = ((5*K^2 : ℕ) : ℝ)⁻¹ / (4*B^2) := by
  rw [ampA, norm_div, div_pow, bell_norm_sq, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  norm_num

theorem ampA_ne [NeZero K] {B : ℝ} (hb : 1 ≤ B) : ampA K B ≠ 0 := by
  have hK : 0 < K := NeZero.pos _
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have h : 0 < ‖ampA K B‖^2 := by rw [ampA_sq]; positivity
  intro e
  simp [e] at h

structure Plan (k K : ℕ) where
  O : Angles k K
  P : Fin K → CMatrix (Fin k)
  Q : Fin K → CMatrix (Fin k)
  C : Fin K → CMatrix (Pair k)
  t : Fin K → ℂ

namespace Plan

variable (D : Plan k K)

structure Good (c B : ℝ) : Prop where
  large : 1 ≤ B
  left : ∀ i, FactorCut (D.P i) c
  right : ∀ i, FactorCut (D.Q i) c
  cal : Calibrated D.O D.P D.Q D.C D.t B

def raw (a : Fin K) : CMatrix (Pair k) := (D.P a ⊗ₖ D.Q a) * (D.O a).val

def branchMatrix (r : AChoice K) : Fin K → CMatrix (Pair k) :=
  match r.2 with
  | none => D.C
  | some (b,_) => if b = 0 then D.C else D.raw

def successA (G : Geometry k) (B : ℝ) (r : AChoice K) : CMatrix (Record k) :=
  testA G (D.branchMatrix r) r.1 (ampA K B)

@[simp] theorem success_primary (G : Geometry k) (B : ℝ) (a : Tag K) :
    D.successA G B (primary a) = testA G D.C a (ampA K B) := rfl

@[simp] theorem success_helper (G : Geometry k) (B : ℝ) (a : Tag K) (b : Bit) :
    D.successA G B (helper a 0 b) = testA G D.C a (ampA K B) := rfl

@[simp] theorem success_raw (G : Geometry k) (B : ℝ) (a : Tag K) (b : Bit) :
    D.successA G B (helper a 1 b) = testA G D.raw a (ampA K B) := rfl

variable {D} {c B : ℝ}

theorem Good.product_bound (g : D.Good c B) (u : Fin K) :
    Bound 1 (D.P u ⊗ₖ D.Q u) := by
  apply Bound.projection
  · rw [Matrix.conjTranspose_kronecker, (g.left u).adjoint, (g.right u).adjoint]
  · rw [← Matrix.mul_kronecker_mul, (g.left u).square, (g.right u).square]

theorem Good.raw_bound (g : D.Good c B) (u : Fin K) : Bound 1 (D.raw u) := by
  have ho := iso_bound (Matrix.mem_unitaryGroup_iff'.mp (D.O u).property)
  simpa [raw] using ho.comp (g.product_bound u) (by norm_num)

theorem Good.all_bound (g : D.Good c B) (r : AChoice K) (u : Fin K) :
    Bound (B^2) (D.branchMatrix r u) := by
  have hc : Bound (B^2) (D.C u) :=
    (Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) (g.cal.bounded u) 2)
  rcases r with ⟨a,_|⟨b,j⟩⟩
  · exact hc
  · fin_cases b
    · exact hc
    · exact (g.raw_bound u).mono (by nlinarith [g.large])

theorem Good.all_range (g : D.Good c B) (r : AChoice K) (u : Fin K) :
    (D.P u ⊗ₖ D.Q u) * D.branchMatrix r u = D.branchMatrix r u := by
  rcases r with ⟨a,_|⟨b,j⟩⟩
  · exact g.cal.range u
  · fin_cases b
    · exact g.cal.range u
    · change (D.P u ⊗ₖ D.Q u) * D.raw u = D.raw u
      rw [raw, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        (g.left u).square, (g.right u).square]

theorem Good.left_range (g : D.Good c B) (r : AChoice K) (u : Fin K) :
    (D.P u ⊗ₖ (1 : CMatrix (Fin k))) * D.branchMatrix r u = D.branchMatrix r u := by
  calc
    _ = (D.P u ⊗ₖ (1 : CMatrix (Fin k))) *
          ((D.P u ⊗ₖ D.Q u) * D.branchMatrix r u) := by rw [g.all_range]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (g.left u).square,
                       Matrix.one_mul,g.all_range]

theorem Good.test_support (g : D.Good c B) (G : Geometry k) (a : Tag K) :
    projX (fun b => D.P (angle a b)) * D.successA G B (primary a) =
      D.successA G B (primary a) := testA_range _ _ _ _ _ (g.left_range (primary a))

theorem Good.stack_bound (g : D.Good c B) (G : Geometry k) :
    Bound 1 (stack (D.successA G B)) := by
  have hx (r : AChoice K) : Bound (‖ampA K B‖^2 * (B^2*4)) (D.successA G B r) :=
    testA_bound G (D.branchMatrix r) r.1 (ampA K B) (g.all_bound r) (sq_nonneg _)
  apply (Precision.stack_bound (D.successA G B) hx).mono
  have hc : Fintype.card (AChoice K) = 5*K^2 := by
    simp [AChoice,Tag,Bit]
    ring
  rw [hc,ampA_sq]
  have hb := g.large
  by_cases h : K = 0
  · simp [h]
  · have hn : (5 : ℝ)*K^2 ≠ 0 := by positivity
    push_cast
    have hb' : B ≠ 0 := by linarith
    apply le_of_eq
    field_simp

theorem Good.iso (g : D.Good c B) (G : Geometry k) :
    ∑ r, (branch (D.successA G B) r)ᴴ * branch (D.successA G B) r = 1 :=
  branch_iso (g.stack_bound G)

theorem Good.calibrate [NeZero K] (g : D.Good c B) (G : Geometry k) (Z : CMatrix (Pair k)) :
    ((K : ℂ)^2)⁻¹ • (∑ a : Tag K, (D.successA G B (primary a))ᴴ *
      ((conj (ampA K B) * ampA K B)⁻¹ • move 0 1
        ((D.O a.1).val * Z * (D.O a.2).valᴴ)) * D.successA G B (primary a)) =
      G.Rᴴ * move 0 1 Z * G.R :=
  calibration_average G D.O D.C g.cal.exact_sum (ampA_ne g.large) Z

end Plan

def filterY (Q : CMatrix (Fin k)) : CMatrix (Record k) :=
  groups (fun _ => (1 : CMatrix (Fin k)) ⊗ₖ Q)

def successB (Q : CMatrix (Fin k)) (r : BChoice) : CMatrix (Record k) :=
  bell 3 • (if r = some 0 then 1 else filterY Q)

theorem stack_B {Q : CMatrix (Fin k)} {c : ℝ} (h : FactorCut Q c) :
    Bound 1 (stack (successB Q)) := by
  have hf : Bound 1 (filterY Q) :=
    groups_bound (fun _ => (Bound.projection Q h.adjoint h.square).tensor_left)
  have hb (r : BChoice) : Bound (‖bell 3‖^2 * 1) (successB Q r) := by
    apply Bound.scalar
    split
    · intro v
      simp
    · exact hf
  apply (stack_bound _ hb).mono
  norm_num [BChoice,Bit,bell_norm_sq]

theorem iso_B {Q : CMatrix (Fin k)} {c : ℝ} (h : FactorCut Q c) :
    ∑ r, (branch (successB Q) r)ᴴ * branch (successB Q) r = 1 :=
  branch_iso (stack_B h)

end QuantumSwitch.Accuracy.Optimal.Precision
