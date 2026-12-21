import Accuracy.Optimal.Moderate.ReadProbe

/-! # Integrating a physical derivative in the answer frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open MeasureTheory

theorem keep_D (b : Bit) {c d : Bit} (hcd : c ≠ d) (r : Pair k)
    {f g h : Basis k → State C} (hf : VectorD (c,r.1) (d,r.2) f g h) :
    VectorD (c,r.1) (d,r.2) (fun V => keep C b V c (f V))
      (fun V => keep C b V c (g V) -
        outMap C (Private k) (Fin k) (bridge b V c d r) (f V))
      (fun V => keep C b V c (h V) +
        outMap C (Private k) (Fin k) (bridge b V d c r.swap) (f V)) := by
  have hu := inFrame_derivative b hcd r hf
  have hv := hf.comp (quiet C b c)
  intro x
  apply ((hu x).add (hv x)).congr <;> intro V <;>
    simp only [keep,LinearMap.add_apply,Pi.add_apply,Pi.sub_apply] <;> ring

theorem wrong_keep (b : Bit) (W : Basis k) {c d : Bit} (hcd : c ≠ d) (v : State C) :
    weight (keep C b W c v) ≤ weight (error C b W d v) := by
  have h := weight_nonneg (error C b W c (error C b W d v))
  rw [error_weight,← keep_weight] at h
  have hg : keep C b W c (error C b W d v) = keep C b W c v := by
    rw [error,map_sub,keep_other b W hcd,sub_zero]
  rwa [hg,sub_nonneg] at h

namespace Trial

variable (T : Trial M)

def workAt (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c d : Bit) (r : Pair k) : ℂ :=
  overlap (T.inject C (keep C b B.V c (full C p A B b c)))
    (T.probe C A.slots B.slots r (fullD C p A B b d c d r)) -
  overlap (T.inject C (keep C b B.V c (fullD C p A B b c d c r.swap) +
      outMap C (Private k) (Fin k) (bridge b B.V d c r.swap) (full C p A B b c)))
    (T.probe C A.slots B.slots r (full C p A B b d))

theorem work_integral (C : Protocol k n) (p : ℝ) (A B : Location k n) (b : Bit)
    {c d : Bit} (hcd : c ≠ d) (r : Pair k) :
    Integrable (fun W => T.workAt C p A (B.frame W) b c d r) unitaryHaarMeasure ∧
      (∫ W, T.workAt C p A (B.frame W) b c d r ∂unitaryHaarMeasure) = 0 := by
  have hf := (keep_D b hcd r (full_D C p A B b c c d r)).comp (T.inject C)
  have hg := (full_D C p A B b d c d r).comp (T.probe C A.slots B.slots r)
  have hu := Haar.integrable (continuous_overlap hf.continuous hg.continuous_first)
  have hv := Haar.integrable (continuous_overlap hf.continuous_second hg.continuous)
  exact ⟨hu.sub hv,(integral_sub hu hv).trans (sub_eq_zero.mpr (hf.ibp hg))⟩

theorem work_entry (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c d : Bit) (r : Pair k) :
    T.workAt C p A B b c d r =
      overlap (T.inject C (keep C b B.V c (full C p A B b c)))
        (T.probe C A.slots B.slots r (fullD C p A B b d c d r)) -
      overlap (T.probe C A.slots B.slots r.swap (fullD C p A B b c d c r.swap))
        (T.inject C (keep C b B.V c (full C p A B b d))) -
      overlap (T.inject C (compress C b B.V c (full C p A B b c)))
        (T.withAnswer C A.slots B.slots r (compress C b B.V d (full C p A B b d))) := by
  rw [workAt,map_add,overlap_add_left,T.keep_through _ _ _ _ _ _ (fullD C p A B b c d c r.swap),
    T.bridge_through,sub_add_eq_sub_sub]

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
