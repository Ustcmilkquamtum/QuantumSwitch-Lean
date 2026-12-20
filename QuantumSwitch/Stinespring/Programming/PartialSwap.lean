import QuantumSwitch.Stinespring.Programming.Swap
import QuantumSwitch.Stinespring.ProgramProduct
import QuantumSwitch.Stinespring.Programming.TraceEstimates

/-!
# One density matrix exponentiation step

The processor applies cos(h) I - i sin(h) S and discards its second
register. It is a fixed physical channel independent of the program.
Substituting the program gives the exact partial-swap channel, with all
cross terms. No product assumption is made on the input and reference.
-/

namespace QuantumSwitch.DME

open QIT Matrix Real Wires

noncomputable section

variable {H R : Type} [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R]

private def quadrature (h : ℝ) : ℂ := -Complex.I * sin h

private theorem quadrature_star (h : ℝ) : star (quadrature h) = -quadrature h := by
  simp only [quadrature, Complex.star_def, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, neg_mul]

private theorem quadrature_square (h : ℝ) :
    quadrature h * quadrature h = -(sin h : ℂ)^2 := by
  rw [← sq, quadrature, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]

private theorem cos_square (h : ℝ) : (cos h : ℂ)^2 = 1 - (sin h : ℂ)^2 := by
  exact_mod_cast Real.cos_sq' h

def coupling (H : Type) [Fintype H] [DecidableEq H] (h : ℝ) : CMatrix (H × H) :=
  (cos h : ℂ) • 1 + quadrature h • swap H

theorem coupling_adjoint (h : ℝ) :
    (coupling H h)ᴴ = (cos h : ℂ) • (1 : CMatrix (H × H)) + (-quadrature h) • swap H := by
  rw [coupling, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, swap_selfAdjoint, quadrature_star]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem coupling_isometry (h : ℝ) : (coupling H h)ᴴ * coupling H h = 1 := by
  rw [coupling_adjoint, coupling]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, swap_involution, smul_add, smul_smul, mul_neg,
    quadrature_square, neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← sq (cos h : ℂ), cos_square]
  ring

theorem coupling_sandwich (h : ℝ) (X : CMatrix (H × H)) :
    coupling H h * X * (coupling H h)ᴴ =
      ((cos h ^ 2 : ℝ) : ℂ) • X +
      ((sin h ^ 2 : ℝ) : ℂ) • (swap H * X * swap H) -
      (Complex.I * (sin h * cos h : ℝ)) • (swap H * X - X * swap H) := by
  rw [coupling_adjoint, coupling]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, neg_mul, quadrature_square, neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_pow, Complex.ofReal_mul, quadrature]
  ring

def couplingIso (H : Type) [Fintype H] [DecidableEq H] (h : ℝ) :
    ReferenceIsometry (H × H) (H × H) := ⟨coupling H h, coupling_isometry h⟩

/-- The processor's two inputs are the working state and a program sample. -/
def processor (H : Type) [Fintype H] [DecidableEq H] (h : ℝ) : Channel (H × H) H :=
  (Channel.traceOutRight H H).comp (Channel.ofReferenceIsometry (couplingIso H h))

def step (σ : State H) (h : ℝ) : Channel H H := Program.decode (processor H h) σ

/-- First discard the sample, including the two ordered cross terms. -/
theorem step_map (σ : State H) (h : ℝ) (X : CMatrix H) :
    (step σ h).map X =
      ((cos h ^ 2 : ℝ) : ℂ) • X +
      ((sin h ^ 2 : ℝ) : ℂ) • (X.trace • σ.matrix) -
      (Complex.I * (sin h * cos h : ℝ)) • commutator σ.matrix X := by
  rw [step, Program.decode_map, processor, Wires.comp_map]
  change (MatrixMap.partialTraceB H H)
    (MatrixMap.ofReferenceIsometry (couplingIso H h) (Matrix.kronecker X σ.matrix)) = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  change (MatrixMap.partialTraceB H H)
    (coupling H h * Matrix.kronecker X σ.matrix * (coupling H h)ᴴ) = _
  rw [coupling_sandwich, map_sub, map_add, map_smul, map_smul, map_smul, map_sub]
  simp only [MatrixMap.partialTraceB_apply, no_swap_trace, both_swap_trace,
    left_swap_trace, right_swap_trace, σ.trace_eq_one, one_smul, commutator]

/-- The replacement channel used in the residual. -/
def replace (σ : State H) : Channel H H := Channel.prepare (fun _ => σ)

theorem replace_map (σ : State H) (X : CMatrix H) :
    (replace σ).map X = X.trace • σ.matrix := by
  rw [replace, Channel.prepare_map, ← Finset.sum_smul]
  rfl

omit [DecidableEq H] in
theorem keep_left (M : CMatrix H) (X : CMatrix (H × R)) (i j : H) (r s : R) :
    (keep R M * X) (i,r) (j,s) = (M * block X r s) i j := by
  rw [keep_mul_apply, Matrix.mul_apply]
  rfl

omit [DecidableEq H] in
theorem keep_right (M : CMatrix H) (X : CMatrix (H × R)) (i j : H) (r s : R) :
    (X * keep R M) (i,r) (j,s) = (block X r s * M) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [mul_ite, Matrix.mul_apply, block]

/-- Step formula on arbitrary input operators including an external reference. -/
theorem step_reference (σ : State H) (h : ℝ) (X : CMatrix (H × R)) :
    ((step σ h).prod (Channel.idChannel R)).map X =
      ((cos h ^ 2 : ℝ) : ℂ) • X +
      ((sin h ^ 2 : ℝ) : ℂ) • (((replace σ).prod (Channel.idChannel R)).map X) -
      (Complex.I * (sin h * cos h : ℝ)) • commutator (keep R σ.matrix) X := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [prod_id_entry, step_map]
  simp only [commutator, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    prod_id_entry, replace_map, keep_left, keep_right]
  rfl

end

end QuantumSwitch.DME
