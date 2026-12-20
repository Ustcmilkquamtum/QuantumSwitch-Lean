import Accuracy.Blocks.Forget

/-! # A public isometry for a fixed continuation of a cut -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T X I Y Z : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype Z]

abbrev Env (X T : Type) := (X × (Fin 2 × T)) × Fin 2

def family (L : Channel X (Fin 2 × T)) :=
  (MatrixMap.exists_kraus_of_choi_psd L.map L.completelyPositive).choose

theorem family_eq (L : Channel X (Fin 2 × T)) : L.map = MatrixMap.ofKraus (family L) :=
  (MatrixMap.exists_kraus_of_choi_psd L.map L.completelyPositive).choose_spec

def lift (L : Channel X (Fin 2 × T)) : Matrix (T × Env X T) X ℂ :=
  Matrix.of fun p x => family L p.2.1 (p.2.2,p.1) x

theorem lift_iso (L : Channel X (Fin 2 × T)) : (lift L)ᴴ * lift L = 1 := by
  have ht : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (family L)) := by
    rw [← family_eq]; exact L.tracePreserving
  have hh : ∑ i, (family L i)ᴴ * family L i = 1 := by
    simpa [MatrixMap.krausAdjoint] using MatrixMap.krausAdjoint_one_of_tracePreserving _ ht
  rw [← hh]
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,lift,Matrix.of_apply,Matrix.sum_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_comm]

theorem lifted_return (L : Channel X (Fin 2 × T)) (G : Z → Matrix X Y ℂ)
    (P : Matrix Y I ℂ) :
    visible (sheet fun z => lift L * G z * P) =
      forget (reference (L.map.comp (MatrixMap.ofKraus G)) P) := by
  rw [family_eq, MatrixMap.ofKraus_comp_ofKraus,reference_kraus,forget_sum,
    visible_sheet (T := Register.of T)]
  simp only [Env,Fintype.sum_prod_type,forget_pure]
  rfl

end QuantumSwitch.Accuracy.Blocks
