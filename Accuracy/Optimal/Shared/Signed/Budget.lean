import Accuracy.Optimal.Shared.Signed.Compression
import Accuracy.Optimal.Shared.Signed.Scale

/-! # One tape operator works simultaneously for all measured net directions -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {k : ℕ} {s : Finset (Vec (Fin k))} (hs : TestNet s)
  {c d : Bit} {t r : ℝ}

def tariff (q : ℕ) (a : Axes k) (c d : Bit) (t : ℝ) :=
  (1 : CMatrix (Tape k q)) + ∑ i, (‖(witness hs c d t i).det‖⁻¹)^Fintype.card (Data k) •
    (a.rep q).act (witness hs c d t i)⁻¹

def budget (q : ℕ) (c d : Bit) (t r : ℝ) := scale r t •
  ((1 : CMatrix (Tape k q)) + Real.exp (-(r*k)) • ∑ j, tariff hs q (axes hs c j) c d t)

variable {q : ℕ} {a : Axes k} {F : Sample k → CMatrix (Tape k q)}

theorem tariff_expect (hf : Law (a.rep q) F) (h : c ≠ d) (ht : t^2 < 1) :
    Expect (fun x => fee hs c d t x • F x) (tariff hs q a c d t) := by
  have he := hf.total.add (Expect.sum Finset.univ fun i => hf.laplace
    (witness hs c d t i) (probe_positive (axes hs d i) h.symm ht))
  simpa only [fee,add_smul,one_smul,Finset.sum_smul] using! he

theorem tariff_nonneg (q : ℕ) (a : Axes k) (h : c ≠ d) (ht : t^2 < 1) :
    0 ≤ tariff hs q a c d t := by
  obtain ⟨F,hf⟩ := a.law q
  exact expect_pos (tariff_expect hs hf h ht) fun x =>
    smul_nonneg (zero_le_one.trans (fee_ge hs c d t x)) (hf.pos x).nonneg

theorem budget_nonneg (q : ℕ) (h : c ≠ d) (ht : t^2 < 1) (r : ℝ) :
    0 ≤ budget hs q c d t r :=
  smul_nonneg (scale_nonneg _ _) (add_nonneg Matrix.PosSemidef.one.nonneg
    (smul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
      tariff_nonneg hs q _ h ht)))

theorem net_bound (q : ℕ) (hk : 1 ≤ (k : ℝ)) (h : c ≠ d)
    (ht : 0 < t) (ht' : t^2 < 1) (hr : 1 ≤ r) (j : Index s) :
    (signedMark q (axes hs c j) c d)ᴴ * signedMark q (axes hs c j) c d ≤
      CFC.sqrt (budget hs q c d t r) ⊗ₖ (1 : CMatrix (Fin k)) := by
  obtain ⟨F,hf⟩ := (axes hs c j).law q
  have hw : Expect (fun x => majorant hs c d t r x • F x)
      (scale r t • ((1 : CMatrix (Tape k q)) + Real.exp (-(r*k)) •
        tariff hs q (axes hs c j) c d t)) := by
    simpa only [majorant,add_smul,mul_smul,one_smul] using
      (hf.total.add ((tariff_expect hs hf h ht').scalar (Real.exp (-(r*k))))).scalar (scale r t)
  refine compression hf.pos hf.total hw (majorant_continuous hs c d t r).measurable
    (fun x => (by positivity : 0 ≤ ‖symbol c d x‖^4).trans
      (symbol_fourth hs hk h ht hr x)) ?_ (symbol_mean hf h) (symbol_fourth hs hk h ht hr)
  exact smul_le_smul_of_nonneg_left (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (Finset.single_le_sum
      (f:=fun i => tariff hs q (axes hs c i) c d t)
      (fun _ _ => tariff_nonneg hs q _ h ht') (Finset.mem_univ j))
        (Real.exp_pos _).le)) (scale_nonneg _ _)

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
