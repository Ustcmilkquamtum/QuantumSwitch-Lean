import Accuracy.Lower.Rare.PolyAmplitude

/-!
# Extraction by the common Haar adjoint bound

The degree budget is the number of retained activations. No loss
depending on the much longer physical schedule is used here.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT MeasureTheory
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_prod)
open QuantumSwitch.Haar (factor invSquare bvalue opened reverseOpen Coeffs OrbitBounds)
open scoped ComplexConjugate

variable {k n r : ℕ} [NeZero k] (C : Protocol k n)

abbrev dims (k r : ℕ) := Fin k × Fin r

def opening (b : Bit) (F : Coeffs (Fin k) (Fin r)) (i j : Fin r) :=
  if b = 0 then opened F i j else reverseOpen F i j

namespace Experiment

variable (G : Experiment k r n) (m : ℕ)

def extracted (b : Bit) : Logical C r := fun z =>
  factor (Fin k) (Fin r) * (invSquare (dims k r) * bvalue G.W G.V
    (opening b (coefficients C G.D G.P G.N b m z.1) z.2.1 z.2.2))

theorem projected_zero (z : Log C) (i j : Fin r) :
    G.projected C m 0 (z,i,j) = factor (Fin k) (Fin r) *
      Haar.amplitude0 (coefficients C G.D G.P G.N 0 m z) G.W G.V i j := by
  simp only [projected,signal,order,ite_true,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Haar.order0_apply,
    ← starRingEnd_apply,map_mul,map_sum,Haar.factor_conj,Haar.amplitude0,
    G.coefficients_value,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem projected_one (z : Log C) (i j : Fin r) :
    G.projected C m 1 (z,i,j) = factor (Fin k) (Fin r) *
      Haar.amplitude1 (coefficients C G.D G.P G.N 1 m z) G.W G.V i j := by
  simp only [projected,signal,order,one_ne_zero,ite_false,Matrix.mulVec,dotProduct,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Haar.order1_apply,
    ← starRingEnd_apply,map_mul,map_sum,Haar.factor_conj,Haar.amplitude1,
    G.coefficients_value,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem defect_zero :
    weight (G.projected C m 0 - G.extracted C m 0) =
      ∑ z, ∑ i, ∑ j, ‖factor (Fin k) (Fin r) * Haar.defect0
        (coefficients C G.D G.P G.N 0 m z) G.W G.V i j‖^2 := by
  simp only [weight,Fintype.sum_prod_type,Pi.sub_apply,G.projected_zero,Haar.defect0,
    extracted,opening,ite_true,mul_sub]

theorem defect_one :
    weight (G.projected C m 1 - G.extracted C m 1) =
      ∑ z, ∑ i, ∑ j, ‖factor (Fin k) (Fin r) * Haar.defect1
        (coefficients C G.D G.P G.N 1 m z) G.W G.V i j‖^2 := by
  simp only [weight,Fintype.sum_prod_type,Pi.sub_apply,G.projected_one,Haar.defect1,
    extracted,opening,one_ne_zero,ite_false,mul_sub]

end Experiment

def adjointCost (A : ℝ) (k r m : ℕ) : ℝ :=
  2 * Haar.errorConst A * (((r:ℝ)/k)^2 + Haar.degreeCost (k*r) m m ^ 2)

set_option maxHeartbeats 600000 in
theorem extracted_error [NeZero r] {D : Positions n} (P : Probability) (N : Noise k r)
    (b : Bit) (m : ℕ) {ι : ColumnMap k r} {ε A : ℝ} (h : Simulates C D ε)
    (he : ε ≤ P.p^4) (hr : 2 ≤ r) (ho : OrbitBounds ι A) :
    (∫ U : Sample k r, weight ((sample D P N ι U).projected C m b -
      (sample D P N ι U).extracted C m b) ∂Haar.law (dims k r)) ≤ adjointCost A k r m * P.p^2 := by
  have hr' : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  have hB : 0 ≤ 2 * P.p^2 := by positivity
  have hf := coefficients_hom C D P N b m
  have hb := coefficients_total C D P N b h he m ι
  have hn := fun z : Log C => degree_le D m z.1
  have hm := fun z : Log C => degree_le Dᶜ m z.1
  have eq : adjointCost A k r m * P.p^2 =
      Haar.errorConst A * (2*P.p^2) *
        (((Fintype.card (Fin r):ℝ)/Fintype.card (Fin k))^2 +
        Haar.degreeCost (Fintype.card (dims k r)) m m ^ 2) := by
    simp only [adjointCost,dims,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [eq]
  rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
  · simp only [Experiment.defect_zero]
    have ht := Haar.control0 (I := Log C) (F := coefficients C D P N 0 m)
      (n := fun z => retainedDegree D m z.1) (m := fun z => retainedDegree Dᶜ m z.1)
      ho hr' hB hf hb hn hm
    exact ht
  · simp only [Experiment.defect_one]
    have ht := Haar.control1 (I := Log C) (F := coefficients C D P N 1 m)
      (n := fun z => retainedDegree D m z.1) (m := fun z => retainedDegree Dᶜ m z.1)
      ho hr' hB hf hb hn hm
    exact ht

end QuantumSwitch.Accuracy.Lower.Rare
