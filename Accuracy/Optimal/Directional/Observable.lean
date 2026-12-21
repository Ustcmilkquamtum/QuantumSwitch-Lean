import Accuracy.Optimal.Directional.Kernel
import Accuracy.Optimal.Directional.Readout

/-!
# Measurability of the two quantities from scalar data

It suffices that each matrix element of the designated measurement
kernel and each coordinate of the chosen directions be measurable
up to a null set. No measurability of the changing output dimensions
is needed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable {X : Register} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → Register}

def Observable (μ : Measure Ω) (J : (z : Ω) → Matrix (Fin k × Y z) X ℂ) : Prop :=
  ∀ i j x y, AEStronglyMeasurable (fun z => kernel (J z) i j x y) μ

def Coordinates (μ : Measure Ω) (x : Ω → Fin k → ℂ) : Prop :=
  ∀ i, AEStronglyMeasurable (fun z => x z i) μ

theorem observable_fixed {V : Register} (J : Ω → Matrix (Fin k × V) X ℂ)
    (h : ∀ i a, AEStronglyMeasurable (fun z => J z i a) μ) :
    Observable (Y := fun _ => V) μ J := by
  intro i j x y
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    (h (i,a) x).star.mul (h (j,a) y)

variable {J : (z : Ω) → Matrix (Fin k × Y z) X ℂ} {x v : Ω → Fin k → ℂ}

theorem Coordinates.letter_measurable (hx : Coordinates μ x) (c : Bit) (i : Fin k)
    (r : Release k) :
    AEStronglyMeasurable (fun z => letter c (x z) i r) μ := by
  rcases r with _|⟨g,a,b⟩
  · exact aestronglyMeasurable_const
  by_cases h : (g,b) = (c,i)
  · simpa only [letter,ite_eq_left h] using hx a
  simp only [letter,ite_eq_right h]
  exact aestronglyMeasurable_const

theorem Coordinates.transfer (hx : Coordinates μ x) (hv : Coordinates μ v)
    (c d : Bit) (r s : Tape k n × Fin k) :
    AEStronglyMeasurable (fun z => C n c d (x z) (v z) r s) μ := by
  rcases r with ⟨r,i⟩
  rcases s with ⟨s,j⟩
  simp only [C,Matrix.of_apply]
  refine aestronglyMeasurable_const.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
  exact ((hx.letter_measurable c i (r m)).mul
    (hv.letter_measurable d j (s m)).star).mul aestronglyMeasurable_const

theorem Observable.bill_measurable (hj : Observable μ J) (f : Tape k n × X → ℂ)
    (M : Ω → CMatrix (Tape k n × Fin k))
    (hm : ∀ i j, AEStronglyMeasurable (fun z => M z i j) μ) :
    AEStronglyMeasurable (fun z => bill (M z) (J z) f) μ := by
  simp_rw [bill_touched,energy,overlap,Matrix.mulVec,dotProduct]
  apply Complex.continuous_re.comp_aestronglyMeasurable
  refine Finset.aestronglyMeasurable_fun_sum _ fun ⟨r,a⟩ _ => ?_
  refine aestronglyMeasurable_const.mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun ⟨s,b⟩ _ => ?_
  simp_rw [touched_entry]
  refine AEStronglyMeasurable.mul ?_ aestronglyMeasurable_const
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hm (r,i) (s,j)).mul (hj i j a b)

theorem Observable.bell (hj : Observable μ J) (f : Tape k n × X → ℂ)
    (d : Bit) (hv : Coordinates μ v) :
    AEStronglyMeasurable (fun z => bellRead f (J z) d (v z)) μ :=
  hj.bill_measurable f (fun z => B n d (v z)) (hv.transfer hv d d)

theorem Observable.signed (hj : Observable μ J) (f : Tape k n × X → ℂ)
    (c d : Bit) (hx : Coordinates μ x) (hv : Coordinates μ v) :
    AEStronglyMeasurable (fun z => signedRead f (J z) c d (x z) (v z)) μ := by
  simp_rw [signed_bill]
  refine hj.bill_measurable f _ fun i j => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    (hx.transfer hv c d a i).star.mul (hx.transfer hv c d a j)

end QuantumSwitch.Accuracy.Optimal.Directional
