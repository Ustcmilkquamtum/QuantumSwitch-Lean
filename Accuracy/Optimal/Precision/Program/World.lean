import Accuracy.Optimal.Precision.Program.Average

/-! # Conditioning on the other public frames -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Function

theorem condition [NeZero k] {f g : World k K → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, (∫ V, f (update x (World.U K) V) ∂unitaryHaarMeasure) ≤
      (∫ V, g (update x (World.U K) V) ∂unitaryHaarMeasure)) :
    (∫ x, f x ∂World.law k K) ≤ ∫ x, g x ∂World.law k K := by
  have hfg : Continuous (fun x => f x - g x) := hf.sub hg
  rw [← sub_nonpos,← integral_sub
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    World.integrate_at (World.U K)
      (hfg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_nonpos
  intro x
  have hu : Continuous (fun V : Basis k => update x (World.U K) V) :=
    (World.replace_continuous (World.U K)).comp (continuous_const.prodMk continuous_id)
  have hf' : Continuous (fun V : Basis k => f (update x (World.U K) V)) := hf.comp hu
  have hg' : Continuous (fun V : Basis k => g (update x (World.U K) V)) := hg.comp hu
  change (∫ V, f (update x (World.U K) V) - g (update x (World.U K) V) ∂unitaryHaarMeasure) ≤ 0
  rw [integral_sub
    (hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact sub_nonpos.mpr (h x)

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

theorem marked_cont :
    Continuous (fun x => markedCost S C a (frames x) p s c e) := by
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun x => changedRow S C a (frames x) p s c e z i) := by
    simp only [changedRow,Finset.sum_apply]
    exact continuous_finsetSum _ fun l _ =>
      (motion_extracted S C a p s c e z e l (filtered S C a s c e z l) i).forward
  exact hc.norm.pow 2

theorem source_cont :
    Continuous (fun x => sourceCost S C a (frames x) p s e) := by
  refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun i _ => ?_
  have hc := (motion_extracted S C a p s e e z e (0,0) 1 i).value
  simp only [Matrix.one_mulVec] at hc
  exact hc.norm.pow 2

def priceRow (R : ℕ) := (112 / (1/13) * (R:ℝ))^2

theorem marked_mean (h : c ≠ e) :
    (∫ x, markedCost S C a (frames x) p s c e ∂World.law k K) ≤
      priceRow R * ((∫ x, sourceCost S C a (frames x) p s e ∂World.law k K) +
        Real.exp (-(R:ℝ))) := by
  let f (x : World k K) := sourceCost S C a (frames x) p s e
  let g (x : World k K) := priceRow R * (f x + Real.exp (-(R:ℝ)))
  have hf : Continuous f := source_cont S C a p s e
  have hg : Continuous g := continuous_const.mul (hf.add continuous_const)
  refine le_trans (condition (marked_cont S C a p s c e) hg ?_) ?_
  · intro x
    have hu : Continuous (fun V : Basis k => update x (World.U K) V) :=
      (World.replace_continuous (World.U K)).comp (continuous_const.prodMk continuous_id)
    have hf' : Continuous (fun V : Basis k => f (update x (World.U K) V)) := hf.comp hu
    unfold g
    rw [integral_const_mul,integral_add
      (hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)]
    simp only [f,frames_update,integral_const,probReal_univ,one_smul]
    exact averaged S C a p s c e h x
  · unfold g
    rw [integral_const_mul,integral_add
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _)]
    simp [f]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
