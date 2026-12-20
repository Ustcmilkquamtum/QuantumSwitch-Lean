import QuantumSwitch.Stinespring.Yoshida.Schur
import QuantumSwitch.Stinespring.Yoshida.Record
import QuantumSwitch.Channels.TraceAverage
import QIT.Symmetry.UnitaryTwirl

/-!
# The permutation decoder realizes the Haar twirl

We use the normalized Haar law from QIT. A change of variables proves
that the mean commutes with every unitary tensor power. Schur–Weyl then
puts the mean in the permutation algebra, and all permutation traces
are unchanged by the twirl. These two properties determine the mean.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def orbit (X : CMatrix (Words n E)) (W : Matrix.unitaryGroup E ℂ) :
    CMatrix (Words n E) :=
  (parallelUnitary n W).val * X * (parallelUnitary n W).valᴴ

theorem parallel_continuous (n : ℕ) :
    Continuous (fun W : Matrix.unitaryGroup E ℂ => (parallelUnitary n W).val) := by
  apply continuous_matrix
  intro x y
  change Continuous (fun W : Matrix.unitaryGroup E ℂ => ∏ j, W.val (x j) (y j))
  apply continuous_finsetProd
  exact fun j _ => continuous_subtype_val.matrix_elem (x j) (y j)

theorem orbit_continuous (X : CMatrix (Words n E)) : Continuous (orbit X) := by
  have h := parallel_continuous (E := E) n
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

theorem orbit_mul (X : CMatrix (Words n E)) (W U : Matrix.unitaryGroup E ℂ) :
    orbit X (W * U) = orbit (orbit X U) W := by
  simp only [orbit, parallelUnitary_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

def rotateMap (n : ℕ) (W : Matrix.unitaryGroup E ℂ) : MatrixMap (Words n E) (Words n E) where
  toFun X := orbit X W
  map_add' X Y := by simp only [orbit, Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by simp [orbit]

variable [Nonempty E]

theorem orbit_integrable (X : CMatrix (Words n E)) :
    Integrable (orbit X) unitaryHaarMeasure :=
  (orbit_continuous X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean (X : CMatrix (Words n E)) : CMatrix (Words n E) :=
  ∫ W, orbit X W ∂unitaryHaarMeasure

theorem mean_invariant (X : CMatrix (Words n E)) (W : Matrix.unitaryGroup E ℂ) :
    orbit (mean X) W = mean X := by
  let L := (rotateMap n W).toContinuousLinearMap
  change L (∫ U, orbit X U ∂unitaryHaarMeasure) = _
  rw [← L.integral_comp_comm (orbit_integrable X)]
  change (∫ U, orbit (orbit X U) W ∂unitaryHaarMeasure) = _
  simp_rw [← orbit_mul]
  exact MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure) (orbit X) W

theorem mean_in_algebra (X : CMatrix (Words n E)) :
    mean X ∈ algebra (permutations E n) := by
  apply schur
  intro W
  have h := congrArg (fun Y => Y * (parallelUnitary n W).val) (mean_invariant X W)
  have hW : (parallelUnitary n W).valᴴ * (parallelUnitary n W).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (parallelUnitary n W).property
  simpa only [orbit, Matrix.mul_assoc, hW, Matrix.mul_one] using h.symm

omit [Nonempty E] in
theorem orbit_trace (X : CMatrix (Words n E)) (W : Matrix.unitaryGroup E ℂ) (g : Perm n) :
    (orbit X W * (op (permutations E n) g)ᴴ).trace =
      (X * (op (permutations E n) g)ᴴ).trace := by
  have hW : (parallelUnitary n W).valᴴ * (parallelUnitary n W).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (parallelUnitary n W).property
  rw [← op_inv, Matrix.trace_mul_comm, orbit, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    perm_parallel_commute, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hW,
    Matrix.one_mul, Matrix.trace_mul_comm]

theorem mean_trace (X : CMatrix (Words n E)) (g : Perm n) :
    ((op (permutations E n) g)ᴴ * mean X).trace = ((op (permutations E n) g)ᴴ * X).trace := by
  let L := (traceTest (op (permutations E n) g)ᴴ).toContinuousLinearMap
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm _ X]
  change L (∫ W, orbit X W ∂unitaryHaarMeasure) = _
  rw [← L.integral_comp_comm (orbit_integrable X)]
  change (∫ W, (orbit X W * (op (permutations E n) g)ᴴ).trace ∂unitaryHaarMeasure) = _
  simp_rw [orbit_trace]
  simp

/-- The same fixed decoder works on every input operator. -/
theorem decoder_twirl (σ : State (Words n E)) (X : CMatrix (Words n E)) :
    (decoder (permutations E n) σ).map ((record (permutations E n)).map X) =
      ∫ W, orbit X W ∂unitaryHaarMeasure :=
  decoder_record_eq _ σ X (mean X) (mean_in_algebra X) (mean_trace X)

end

end QuantumSwitch.Yoshida
