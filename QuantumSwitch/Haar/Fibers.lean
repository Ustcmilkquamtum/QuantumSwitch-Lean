import QuantumSwitch.Haar.Double

/-! # Fubini formulas for the two orthogonal projections -/

open QIT Finset MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ι : K ↪ E} {f a b p : Cont E}

theorem pair_integrable {X : Type} [NormedAddCommGroup X] {f : Pairs E → X}
    (hf : Continuous f) : Integrable f (law E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def massL (f : Cont E) (V : Frame E) : ℝ := mass fun U => f (U,V)
def massR (f : Cont E) (U : Frame E) : ℝ := mass fun V => f (U,V)

theorem massL_int (f : Cont E) : Integrable (massL f) unitaryHaarMeasure :=
  (pair_integrable (f.continuous.norm.pow 2)).integral_prod_right

theorem massR_int (f : Cont E) : Integrable (massR f) unitaryHaarMeasure :=
  (pair_integrable (f.continuous.norm.pow 2)).integral_prod_left

theorem massL_eq (f : Cont E) :
    ‖embedL E f‖^2 = ∫ V, massL f V ∂unitaryHaarMeasure := by
  rw [embedL_sq]
  exact integral_prod_symm _ (pair_integrable (f.continuous.norm.pow 2))

theorem massR_eq (f : Cont E) :
    ‖embedL E f‖^2 = ∫ U, massR f U ∂unitaryHaarMeasure := by
  rw [embedL_sq]
  exact integral_prod _ (pair_integrable (f.continuous.norm.pow 2))

theorem bipL_eq (f g : Cont E) : bip f g =
    ∫ V, pairing (fun U => f (U,V)) (fun U => g (U,V)) ∂unitaryHaarMeasure := by
  rw [bip_def]
  exact integral_prod_symm _ (pair_integrable (f.continuous.star.mul g.continuous))

theorem bipR_eq (f g : Cont E) : bip f g =
    ∫ U, pairing (fun V => f (U,V)) (fun V => g (U,V)) ∂unitaryHaarMeasure := by
  rw [bip_def]
  exact integral_prod _ (pair_integrable (f.continuous.star.mul g.continuous))

theorem Square.loss (h : Square ι f a b p) :
    ‖embedL E (f-p)‖^2 ≤ ‖embedL E (f-a)‖^2 + ‖embedL E (f-b)‖^2 := by
  rw [massL_eq,massL_eq,massL_eq,← integral_add (massL_int _) (massL_int _)]
  refine integral_mono (massL_int _) ((massL_int _).add (massL_int _)) fun V => ?_
  let F : Func E := fun U => f (U,V)
  let A : Func E := fun U => a (U,V)
  let B : Func E := fun U => b (U,V)
  let P : Func E := fun U => p (U,V)
  have ha : Projects ι F A := h.left V
  have hb : Projects ι B P := h.left' V
  have hp : Projects ι P P := ⟨hb.out,hb.poly,fun _ => by simp [pairing]⟩
  change mass (F-P) ≤ mass (F-A) + mass (F-B)
  rw [(ha.sub hp).pythagoras,sub_sub_sub_cancel_right,add_comm]
  exact add_le_add le_rfl (ha.sub hb).le

end QuantumSwitch.Haar
