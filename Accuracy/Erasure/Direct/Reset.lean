import Accuracy.Cut.Polynomial
import Accuracy.Cut.Ideal

/-!
# The full-input extension used by the direct dilation experiment

The code has codimension one. A query on its orthogonal complement resets
to a fixed pure code state, with a separate private label. In a fixed
history this outcome has degree zero in both erasure variables.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score

variable {T X Y : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e x₀ : T) (K L : CMatrix I)

def resetTrial : Trial T I :=
  { trial V e K L with extra := Matrix.single x₀ e (1 : ℂ) }

theorem gram (h : Kᴴ * K + Lᴴ * L = 1) (hp : Code.perp V = Matrix.single e e 1) :
    ∑ i, ((resetTrial V e x₀ K L).ops i)ᴴ * (resetTrial V e x₀ K L).ops i = 1 := by
  rw [← trial_gram V e K L h]
  simp only [Fintype.sum_sum_type, Trial.ops, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    resetTrial, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [show (trial V e K L).extra = Code.perp V from rfl,
    Code.perp_adjoint, Code.perp_idem, hp]

def resetChannel (h : Kᴴ * K + Lᴴ * L = 1) (hp : Code.perp V = Matrix.single e e 1) :
    Channel T T where
  map := MatrixMap.ofKraus (resetTrial V e x₀ K L).ops
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using gram V e x₀ K L h hp
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

theorem reset_run (h : Kᴴ * K + Lᴴ * L = 1) (hp : Code.perp V = Matrix.single e e 1) :
    (resetChannel V e x₀ K L h hp).map = (resetTrial V e x₀ K L).run :=
  (Trial.run_eq _).symm

theorem reset_ideal (h : Kᴴ * K + Lᴴ * L = 1) (hp : Code.perp V = Matrix.single e e 1)
    (he : Outside V e) :
    reference (resetChannel V e x₀ K L h hp).map (bell V) = ideal V e K L := by
  have hz : Matrix.single x₀ e (1 : ℂ) * V.matrix = 0 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul,
      show ∀ i, V.matrix e i = 0 from he]
  change reference (MatrixMap.ofKraus (resetTrial V e x₀ K L).ops) _ = _
  rw [reference_kraus]
  simp only [Trial.ops, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, resetTrial, data_bell, loss_bell]
  rw [bell, Matrix.mul_smul, hz, smul_zero, pure_zero, zero_add]
  rfl

theorem homogeneous (d : Path T X Y) (y : Y) (x : X) :
    (fun K L z => d.eval (resetTrial V e x₀ K L) z y x) ∈ span I d.m d.q := by
  induction d with
  | done => exact constant_mem _
  | pre U p ih =>
    change (fun K L z => (p.eval (resetTrial V e x₀ K L) z * U) y x) ∈ span I p.m p.q
    simp only [Matrix.mul_apply]
    apply span_sum
    intro r
    exact span_mul (ih y r) _
  | @extra R Y p ih =>
    change (fun K L z => (p.eval (resetTrial V e x₀ K L) z *
      (Matrix.single x₀ e (1 : ℂ) ⊗ₖ (1 : CMatrix R))) y x) ∈ span I p.m p.q
    simp only [Matrix.mul_apply]
    apply span_sum
    intro r
    exact span_mul (ih y r) _
  | @data R Y p ih =>
    change (fun K L z => (p.eval (resetTrial V e x₀ K L) z *
      ((V.matrix * K * V.matrixᴴ) ⊗ₖ (1 : CMatrix R))) y x) ∈ span I p.m (p.q+1)
    simp only [right_kron]
    apply span_sum
    intro r
    exact span_mul (span_data_head V (ih y r) r.1 x.1) _
  | @loss R Y p ih =>
    change (fun K L (z : Words (p.m+1) I) =>
      (p.eval (resetTrial V e x₀ K L) (fun i => z i.succ) *
      ((Matrix.single e (z 0) (1 : ℂ) * L * V.matrixᴴ) ⊗ₖ (1 : CMatrix R))) y x)
      ∈ span I (p.m+1) p.q
    simp only [right_kron]
    apply span_sum
    intro r
    exact span_mul (span_loss_head V e (ih y r) r.1 x.1) _


theorem code_basis (f : Option I ≃ T) :
    ∃ U : ReferenceIsometry I T, Outside U (f none) ∧
      Code.perp U = Matrix.single (f none) (f none) 1 ∧
      ∀ j i, U.matrix (f (some j)) i = if j = i then 1 else 0 := by
  let g : I → T := fun i => f (some i)
  have hg : Function.Injective g := fun _ _ h => Option.some.inj (f.injective h)
  let U := ReferenceIsometry.ofInjective g hg
  have hu (x : Option I) (i : I) :
      U.matrix (f x) i = if x = some i then 1 else 0 := by
    change (if f x = f (some i) then (1 : ℂ) else 0) = _
    simp
  refine ⟨U, fun i => by simp [hu], ?_, fun j i => by simp [hu]⟩
  ext x y
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  cases a <;> cases b <;>
    simp [Code.perp, Matrix.one_apply, Matrix.mul_apply, hu]

end QuantumSwitch.Accuracy.Erasure.Direct
