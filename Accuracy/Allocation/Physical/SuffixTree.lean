import Accuracy.Allocation.Physical.SuffixModel

/-! # Purifying the adaptive continuation of a named slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T X Y R : Register} {M N : ℕ} {Ω : Finset (Slots M N)}
    (C : Layout I T) {p : ℝ}

namespace Suffix

theorem build (hp : 0 ≤ p) (hp' : p ≤ 1) (d : Block T X Y Ω) :
    ∃ F : Suffix I X Y, Represents C p d F := by
  classical
  induction d with
  | @finish X Y D =>
    obtain ⟨K,hK⟩ := MatrixMap.exists_kraus_of_choi_psd D.map D.completelyPositive
    let F : Suffix I X Y := ⟨Register.of (X × Y), fun i => Tape.pure (K i)⟩
    refine ⟨F,fun i => rfl,?_,?_⟩
    · intro Z s t ρ
      rw [Circuit.run,hK]
      exact Finset.sum_congr rfl fun i _ => Tape.value_pure (K i) (L Z) s t ρ
    · intro Z _ α β
      exact Finset.sum_eq_zero fun i _ => Tape.loss_pure (K i) (L Z) _
  | @query Y Ω j hj R next ih =>
    obtain ⟨G,hG⟩ := ih
    rcases j with j|j
    · exact ⟨addCall G C p, hG.step (hG.sound hp hp') j hj⟩
    · refine ⟨G,?_,?_,hG.cancel⟩
      · rw [count_skip]
        exact hG.length
      · intro Z s t ρ
        rw [hG.run,Circuit.run,LinearMap.comp_apply]
        exact congrArg (next.run (passive (T := T) (active C p Z s t))) (passive_run (T := T) R ρ).symm
  | @branch X Y Ω ι inst U B next ih =>
    choose G hG using ih
    choose K hK using fun i => MatrixMap.exists_kraus_of_choi_psd (B.op i) (B.cp i)
    let F := Ensemble.bundle (fun i => Ensemble.bundle
      (fun k : X × U i => place (G i) (K i k) 0))
    refine ⟨F,?_,?_,?_⟩
    · simp only [F,Ensemble.each_bundle,place,Ensemble.each_map]
      exact fun i _ => (hG i).length
    · intro Z s t ρ
      rw [Circuit.run,LinearMap.sum_apply,process]
      unfold F
      rw [Ensemble.total_bundle]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Ensemble.total_bundle,LinearMap.comp_apply,hK]
      change ∑ k, process (place (G i) (K i k) 0) Z s t ρ =
        (next i).run _ (∑ k, K i k * ρ * (K i k)ᴴ)
      simp only [process_place,pow_zero,one_smul,(hG i).run,map_sum]
    · intro Z hz α β
      rw [marked]
      unfold F
      rw [Ensemble.total_bundle]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Ensemble.total_bundle]
      refine Finset.sum_eq_zero fun k _ => ?_
      change marked (place (G i) (K i k) 0) Z α β = 0
      rw [marked_place,(hG i).cancel Z hz,Matrix.mul_zero,Matrix.zero_mul]

end Suffix
end QuantumSwitch.Accuracy.Allocation.Physical
