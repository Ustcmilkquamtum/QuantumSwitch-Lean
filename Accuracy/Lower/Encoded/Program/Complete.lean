import Accuracy.Lower.Encoded.Program.Family

/-!
# A pure-input variational criterion for the complete trace distance
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]

omit [DecidableEq X] in
theorem column_expansion (V : CMatrix X) :
    V * Vᴴ = ∑ i, Matrix.vecMulVec (V.col i) (star (V.col i)) := by
  ext a b
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.vecMulVec]

omit [DecidableEq X] in
theorem column_sum (V : CMatrix X) :
    (V * Vᴴ).trace = (∑ i, weight (V.col i) : ℝ) := by
  rw [column_expansion,Matrix.trace_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => weight_outer _

theorem complete_of_test {Φ Ψ : Channel X X} {A : I → CMatrix X} {B : J → CMatrix X} {a : ℝ}
    (hA : Φ.map = MatrixMap.ofKraus A) (hB : Ψ.map = MatrixMap.ofKraus B)
    (h : ∀ (R : Type) [Fintype R] [DecidableEq R] (u : X × R → ℂ)
      (M : CMatrix (X × R)), Bound 1 M →
      ‖Frame.test A u u M - Frame.test B u u M‖ ≤ (2*a) * weight u) :
    CompleteBound Φ Ψ a := by
  intro R _ _ ρ
  obtain ⟨V,hV⟩ := ProgrammedSwitch.factor ρ
  have ht : ∑ i, weight (V.col i) = 1 := by
    apply Complex.ofReal_injective
    rw [← column_sum,hV,ρ.trace_eq_one,Complex.ofReal_one]
  let x := MatrixMap.kron Φ.map (Channel.idChannel R).map
  let y := MatrixMap.kron Ψ.map (Channel.idChannel R).map
  change (1/2 : ℝ) * traceNorm (x ρ.matrix - y ρ.matrix) ≤ a
  obtain ⟨M,hM⟩ := traceNorm_variational_exists_unitary_abs_trace (x ρ.matrix - y ρ.matrix)
  have hb : Bound 1 M.val := by
    intro v
    rw [one_mul]
    have he : M.valᴴ * M.val = 1 := Matrix.mem_unitaryGroup_iff'.mp M.property
    have hw := gram_energy M.val v
    rw [he,Matrix.one_mulVec,overlap_self] at hw
    exact (Complex.ofReal_injective hw).symm.le
  have he (i : X × R) :
      ‖((x (Matrix.vecMulVec (V.col i) (star (V.col i))) -
         y (Matrix.vecMulVec (V.col i) (star (V.col i)))) * M.val).trace‖ ≤
      2*a * weight (V.col i) := by
    have hh := h R (V.col i) M.val hb
    rw [Frame.test_trace,Frame.test_trace,← hA,← hB] at hh
    rw [Matrix.sub_mul,Matrix.trace_sub]
    exact hh
  have hd := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)
  rw [← Finset.mul_sum,ht,mul_one,← Matrix.trace_sum,← Matrix.sum_mul,
    Finset.sum_sub_distrib,← map_sum,← map_sum,← column_expansion,hV] at hd
  rw [← hM]
  change (1/2 : ℝ) * ‖((x ρ.matrix - y ρ.matrix) * M.val).trace‖ ≤ a
  linarith only [hd]

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
