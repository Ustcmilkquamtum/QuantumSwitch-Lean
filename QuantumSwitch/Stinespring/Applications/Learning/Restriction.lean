import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Channels.WireMaps

/-!
# Restriction of a common dilation

Feed the same fixed auxiliary basis vector at each use. Both the extra
system output and the original environment form the new environment.
The formula is pointwise in V, so every common draw yields one common
dilation on the smaller space.
-/

namespace QuantumSwitch.Learning

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {T H E : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]
  [Fintype E] [DecidableEq E]
  (g : H) (V : ReferenceIsometry (T × H) ((T × H) × E))

def restrictIso : ReferenceIsometry T (T × (H × E)) where
  matrix := Matrix.of fun r x => V.matrix ((r.1,r.2.1),r.2.2) (x,g)
  isometry := by
    ext x y
    have he := congrArg (fun A => A (x,g) (y,g)) V.isometry
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true] using he

theorem restrict_entry (X : CMatrix T) (x y : T) (h : H) (e : E) :
    ((restrictIso g V).matrix * X * (restrictIso g V).matrixᴴ) (x,h,e) (y,h,e) =
      (V.matrix * (Matrix.kronecker X (Matrix.single g g (1 : ℂ))) * V.matrixᴴ) ((x,h),e) ((y,h),e) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    restrictIso, Matrix.kronecker, Matrix.single_apply, ite_and,
    Finset.sum_ite_irrel, ite_mul, mul_ite]

theorem restrict_output (N : Channel T T) (U : Channel H H) (hv : V.outputChannel = N.prod U) :
    (restrictIso g V).outputChannel = N := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  ext x y
  have he (h : H) :
      (∑ e, ((restrictIso g V).matrix * X * (restrictIso g V).matrixᴴ) (x,h,e) (y,h,e)) =
        N.map X x y * U.map (Matrix.single g g 1) h h := by
    change _ = (Matrix.kronecker (N.map X) (U.map (Matrix.single g g 1))) (x,h) (y,h)
    rw [← prod_map, ← hv, ReferenceIsometry.outputChannel_map]
    simp_rw [restrict_entry]
    rfl
  rw [ReferenceIsometry.outputChannel_map]
  change (∑ p : H × E, ((restrictIso g V).matrix * X * (restrictIso g V).matrixᴴ)
    (x,p) (y,p)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  rw [← Finset.mul_sum]
  change N.map X x y * (U.map (Matrix.single g g 1)).trace = _
  rw [U.tracePreserving, Matrix.trace_single_eq_same, mul_one]

def restrict {N : Channel T T} {U : Channel H H} (v : Dilation (N.prod U) E) :
    Dilation N (H × E) where
  iso := restrictIso g v.iso
  realizes := restrict_output g v.iso N U v.realizes

end

end QuantumSwitch.Learning
