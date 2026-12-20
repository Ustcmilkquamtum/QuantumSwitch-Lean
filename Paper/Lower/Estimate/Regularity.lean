import Paper.Lower.Estimate.Average

/-!
# Integrability of the polynomial replacement error
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {T : Register} {R I : Type} [Fintype I] [Fintype R]
  (P : I → Coeffs T R)

theorem D₀_continuous :
    Continuous (fun Z : Haar.Inputs T R => D₀ Z.1 Z.2 P) := by
  unfold D₀ Haar.defect0 Haar.amplitude0
  refine continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.pow (Continuous.norm
      (continuous_const.mul (Continuous.sub ?_ (continuous_const.mul
        (Haar.bvalue_continuous _))))) _
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => Continuous.mul ?_ (Haar.bvalue_continuous _)
  exact ((Complex.continuous_conj.comp (continuous_fst.matrix_elem _ _)).mul
    (Complex.continuous_conj.comp (continuous_snd.matrix_elem _ _)))

theorem D₁_continuous :
    Continuous (fun Z : Haar.Inputs T R => D₁ Z.1 Z.2 P) := by
  unfold D₁ Haar.defect1 Haar.amplitude1
  refine continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.pow (Continuous.norm
      (continuous_const.mul (Continuous.sub ?_ (continuous_const.mul
        (Haar.bvalue_continuous _))))) _
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => Continuous.mul ?_ (Haar.bvalue_continuous _)
  exact ((Complex.continuous_conj.comp (continuous_snd.matrix_elem _ _)).mul
    (Complex.continuous_conj.comp (continuous_fst.matrix_elem _ _)))

variable [DecidableEq R] [Nonempty R] [Nonempty T] {n q : ℕ}
  (L : Plan T R q n) (ι : T ↪ T × R)

namespace Plan

theorem defect_integrable (s : Mask n) :
    Integrable (fun X : Pairs (T × R) => L.defect s (cols ι X.1) (cols ι X.2)) (law (T × R)) :=
  Haar.columns_integrable ι (L.defect s)
    ((D₀_continuous _).add (D₁_continuous _))

theorem residual_integrable (η : ℝ) :
    Integrable (fun X : Pairs (T × R) => L.residual η (cols ι X.1) (cols ι X.2)) (law (T × R)) :=
  integrable_finsetSum Finset.univ fun s _ => (L.defect_integrable ι s).const_mul (prob η s)

end Plan

end

end QuantumSwitch.Paper.Lower.Estimate
