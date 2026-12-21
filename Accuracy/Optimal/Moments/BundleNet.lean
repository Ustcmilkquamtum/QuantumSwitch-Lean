import Accuracy.Optimal.Moments.ProjectCost

/-! # The finite net inequality before integrating the common readout -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {F : Type} [Fintype F] [DecidableEq F]
  {T : ℝ} {R : CMatrix (Tape k q)} {s : Finset (Vec (Fin k))}

omit [NeZero k] in
theorem bundle_anti (X : Register) (c e : Bit) (Z : CMatrix (Fin k)) (ξ : X × F × Tape k q → ℂ) :
    Anti (fun v => Column.column (bundle q X F c e v Z) ξ) := by
  have hh (A : CMatrix (Release k)) :
      collectiveOp q A = (homogeneous (Release k) q).gen A := rfl
  constructor
  · intro u w
    funext y
    simp only [Column.column,bundle,symbol,mark_add,hh,map_add,smul_add,Finset.sum_add_distrib,
      stow_add,Matrix.add_mulVec,Pi.add_apply]
  intro a u
  have hc (b : ℂ) (D : CMatrix (Tape k q)) : b • conj a • D = conj a • b • D :=
    smul_comm _ _ _
  funext y
  simp only [Column.column,bundle,symbol,mark_scale,hh,map_smul,hc,← Finset.smul_sum,stow_scale,
    Matrix.smul_mulVec,Pi.smul_apply]

omit [NeZero k] in
theorem reflected (hs : TestNet s) (x : Vec (Fin k)) (hx : x ∈ s) : weight (reflect x) = 1 := by
  rw [reflect_weight,hs.unit x hx,one_pow]

theorem Interpolates.net (h : Interpolates R B) (hb : 0 ≤ B) (hR : Rᴴ = R)
    (hR' : R*R = R) (hq : 1 ≤ (q:ℝ)) (ht : 1 ≤ T) (hm : m ≤ k) (hne : c ≠ e)
    (hs : TestNet s) (hv : weight v = 1) (Z : CMatrix (Fin k)) (ξ : X × F × Tape k q → ℂ) :
    Column.mass (bundle q X F c e v Z) 1 ξ ≤ 4 * (
      2*terminal q (T+B) ‖Z‖ * weight ξ +
      levelPrice k q m * ‖Z‖^2 * weight (leftover R ξ) +
      4*((∑ t ∈ s, Column.mass (bundle q X F c e (reflect t) Z) (m+1) ξ) / (T*(q:ℝ)^2)^m)) := by
  rw [← Column.weight_column]
  have ht' := zero_lt_one.trans_le ht
  have hh (t : Vec (Fin k)) :=
    Column.mass_nonneg (bundle q X F c e (reflect t) Z) (m+1) ξ
  apply (bundle_anti X c e Z ξ).net hs _ _ hv
  · have h₁ := weight_nonneg ξ
    have h₂ := weight_nonneg (leftover R ξ)
    have h₃ := Finset.sum_nonneg (s := s) (fun t _ => hh t)
    unfold levelPrice terminal
    positivity
  intro t hts
  rw [Column.weight_column]
  refine (h.complete hb hR hR' hq ht hm hne (reflected hs t hts) Z ξ).trans ?_
  gcongr
  exact Finset.single_le_sum (fun t _ => hh t) hts

end QuantumSwitch.Accuracy.Optimal.Moments
