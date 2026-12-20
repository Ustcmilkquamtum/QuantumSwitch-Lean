import Accuracy.Score.Wirtinger.Branch
import Accuracy.Score.Wirtinger.Line

/-!
# The product rule before averaging over the unitary

All successful factors enter only on the ket side of the derivative.
The remaining derivative inserts the negative of B at a single lost
position in the metric 1-Kᴴ K.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K V : CMatrix I} {q m : ℕ}

def monomialD (q : ℕ) (K V : CMatrix I) : Matrix (Pairs q I) Unit ℂ :=
  Matrix.of fun ij _ => (∑ t : Fin q, site K V t) ij.1 ij.2

omit [Fintype I] [DecidableEq I] in
theorem site_zero {n : ℕ} (K : CMatrix I) (t : Fin n) : site K 0 t = 0 := by
  ext i j
  simp [site_entry]

omit [Fintype I] [DecidableEq I] in
theorem site_neg {n : ℕ} (K V : CMatrix I) (t : Fin n) :
    site K (-V) t = -site K V t := by
  simpa only [zero_sub, site_zero] using site_sub K 0 V t

omit [Fintype I] [DecidableEq I] in
theorem monomial_jet (q : ℕ) (K V : CMatrix I) :
    Jet 0 (fun x => monomial q (line K V x)) (fun _ _ => monomialD q K V) := by
  have h := (line_jet K V).power q
  simp only [line_zero] at h
  exact ⟨fun a _ => h.smooth a.1 a.2, fun i j a _ => h.diff i j a.1 a.2⟩

omit [Fintype I] [DecidableEq I] in
theorem monomial_adjoint_jet (q : ℕ) (K V : CMatrix I) :
    Jet 0 (fun x => (monomial q (line K V x))ᴴ) (fun _ _ => 0) := by
  have h := (line_adjoint_jet K V).power q
  simp only [site_zero, Finset.sum_const_zero] at h
  have he (x : Raw Unit) (a : Unit) (b : Pairs q I) :
      (monomial q (line K V x))ᴴ a b = power q (line K V x)ᴴ b.2 b.1 := by
    rw [← power_adjoint]; rfl
  constructor
  · intro a b
    simp only [he]
    exact h.smooth b.2 b.1
  · intro i j a b
    simp only [he]
    exact h.diff i j b.2 b.1

def ket (H : Branch I m q) (K : CMatrix I) := H * monomial q K
def ketD (H : Branch I m q) (K V : CMatrix I) := H * monomialD q K V

omit [DecidableEq I] in
theorem ket_jet (H : Branch I m q) (K V : CMatrix I) :
    Jet 0 (fun x => ket H (line K V x)) (fun _ _ => ketD H K V) :=
  (monomial_jet q K V).left H

omit [DecidableEq I] in
theorem bra_jet (H : Branch I m q) (K V : CMatrix I) :
    Jet 0 (fun x => (ket H (line K V x))ᴴ) (fun _ _ => 0) := by
  simp only [ket, Matrix.conjTranspose_mul]
  simpa only [Matrix.zero_mul] using (monomial_adjoint_jet q K V).right Hᴴ

theorem metric_jet (m : ℕ) (hk : IsUnit K) (B : CMatrix I) :
    Jet 0 (fun x => power m (1 - gram (line K (lift K B) x)))
      (fun _ _ => -(∑ t : Fin m, site (1 - gram K) B t)) := by
  have h := ((Jet.const 0 (1:CMatrix I)).sub
    ((line_adjoint_jet K (lift K B)).mul (line_jet K (lift K B)))).power m
  simpa only [gram, line_zero, Matrix.zero_mul, zero_add, zero_sub, lift_id hk,
    site_neg, Finset.sum_neg_distrib] using h

theorem raw_eq (H : Branch I m q) (K : CMatrix I) :
    raw H K = partialTraceB (ket H K * (ket H K)ᴴ *
      ((1 : CMatrix I) ⊗ₖ power m (1 - gram K))) := by
  simp only [raw, ket, reduction, transpose_transpose, conjTranspose_mul, Matrix.mul_assoc]

def ketTerm (H : Branch I m q) (K B : CMatrix I) : CMatrix I :=
  partialTraceB (ketD H K (lift K B) * (ket H K)ᴴ *
    ((1 : CMatrix I) ⊗ₖ power m (1 - gram K)))

def metricTerm (H : Branch I m q) (K B : CMatrix I) : CMatrix I :=
  partialTraceB (ket H K * (ket H K)ᴴ *
    ((1 : CMatrix I) ⊗ₖ ∑ t : Fin m, site (1 - gram K) B t))

theorem raw_D (H : Branch I m q) (hk : IsUnit K) (B : CMatrix I) :
    D (raw H) K (lift K B) = ketTerm H K B - metricTerm H K B := by
  apply line_D ((raw_smooth H).differentiable (by simp) K)
  have h := (((ket_jet H K (lift K B)).mul (bra_jet H K (lift K B))).mul
    ((metric_jet m hk B).spectator (1 : CMatrix I))).marginal
  have hn (A : CMatrix (Words m I)) : (1:CMatrix I) ⊗ₖ (-A) = -((1:CMatrix I) ⊗ₖ A) := by
    ext i j; simp
  change Jet 0 (fun x => raw H (line K (lift K B) x)) (fun _ _ => ketTerm H K B - metricTerm H K B)
  simp only [raw_eq]
  simpa only [ketTerm, metricTerm, line_zero, Matrix.mul_zero, add_zero,
    hn, Matrix.mul_neg, ← sub_eq_add_neg, partialTraceB_sub]
    using h

end QuantumSwitch.Accuracy.Score.Wirtinger
