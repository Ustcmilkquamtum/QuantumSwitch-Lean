import Paper.Threshold.Order
import Paper.Threshold.Phase
import QuantumSwitch.Stinespring.Visibility.Experiment

/-! # The half-error threshold and its saturation on identity channels -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Threshold

theorem simulates (T : Register) : (circuit T).Simulates (1/2) := by
  intro A B
  have he : SwitchCircuit.output (circuit T) A B =
      (Wires.dephase Prod.fst).comp (qSwitch A B) :=
    Wires.channel_eq_of_map_eq (LinearMap.ext (output A B))
  rw [he]
  exact threshold _

theorem cost (T : Register) : Q T (1/2) ≤ 2 := by
  simpa using (simulates T).cost

variable {T : Type} [Fintype T] [DecidableEq T]

theorem identity_switch (X : CMatrix (Fin 2 × T)) :
    (qSwitch (Channel.idChannel T) (Channel.idChannel T)).map X = X := by
  have hs : switchOp (1 : CMatrix T) 1 = 1 := by
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases h : c = d <;> simp [h,Matrix.one_apply]
  rw [qSwitch_map_eq_ofKraus _ _ (K := fun _ : Unit => (1 : CMatrix T))
    (L := fun _ : Unit => 1) rfl rfl]
  simp [hs,MatrixMap.ofKraus]

theorem plus_gram (ρ : State T) :
    let X := (Visibility.plus.state.prod ρ).matrix
    let Y := (Wires.dephase Prod.fst).map X
    (Y-X)ᴴ * (Y-X) = Yᴴ * Y := by
  have he (a b : Fin 2) (x y : T) :
      (Visibility.plus.state.prod ρ).matrix (a,x) (b,y) =
        DME.halfAmp * star DME.halfAmp * ρ.matrix x y := rfl
  dsimp only
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.sub_apply,Wires.dephase_entry,he,Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

theorem attained {H : Register} (ρ : State H) :
    let A := Channel.idChannel H
    let X := Visibility.plus.state.prod ρ
    let P := SwitchCircuit.output (circuit H) A A
    (P.applyState X).normalizedTraceDistance ((qSwitch A A).applyState X) = 1/2 := by
  let X := Visibility.plus.state.prod ρ
  let Y := (Wires.dephase Prod.fst).applyState X
  change (1/2:ℝ) * traceNorm ((SwitchCircuit.output (circuit H) _ _).map X.matrix -
    (qSwitch (Channel.idChannel H) (Channel.idChannel H)).map X.matrix) = 1/2
  rw [output,identity_switch,traceNorm_eq_of_conjTranspose_mul_eq (plus_gram ρ)]
  change (1/2:ℝ) * traceNorm Y.matrix = _
  rw [DME.traceNorm_state,mul_one]

end QuantumSwitch.Paper.Threshold
