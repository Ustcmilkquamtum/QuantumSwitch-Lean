import Accuracy.Lower.Frame.Law

/-!
# Moving the two metric derivatives onto the sampling weights

Each summand separates into a product in two independent variables.
Apply the one-word integration identity to each factor and reassemble
the observable by contracting the common active row.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Type} [Fintype J] {K : ℝ}

namespace Diagram

theorem score_expand (d : Diagram k J) (I : Finset (Pair k)) (Z W S T : CMatrix (Pair k))
    (a : Array2 k J) :
    d.measured Z W (scorePair I S T) a =
      ∑ p ∈ I, ∑ e, ∑ i, ∑ j, a e i j *
        (S i p * (d.first e).value Z * (T j p * (d.second e).value W)) := by
  rw [measured_apply]
  simp only [against,scorePair,Matrix.of_apply,read,LinearMap.coe_mk,AddHom.coe_mk]
  have he (i j : Pair k) :
      (∑ p ∈ I, S i p * T j p) *
        (∑ e, a e i j * ((d.first e).value Z * (d.second e).value W)) =
        ∑ p ∈ I, ∑ e, a e i j * (S i p * (d.first e).value Z * (T j p * (d.second e).value W)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem weighted_expand (d : Diagram k J) (I : Finset (Pair k)) (Z W P D : CMatrix (Pair k))
    (a : Array2 k J) (x y : ℂ) :
    (x * y) * d.response I Z W P D a =
      ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ e, ∑ i, ∑ j, a e i j *
        (x * (d.first e).direction Z P p i * (y * (d.second e).direction W D p j)) := by
  simp only [response_direction, Finset.mul_sum]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  ring

end Diagram

namespace Law

def density (l : Law k μ K) (z : Ω × Ω) : ℝ := l.w z.1 * l.w z.2

def score (l : Law k μ K) (z : Ω × Ω) : CMatrix (Pair k) := scorePair l.I (l.S z.1) (l.S z.2)

def response (l : Law k μ K) (d : Diagram k J) (a : Array2 k J) (z : Ω × Ω) : ℂ :=
  d.response l.I (l.Z z.1) (l.Z z.2) (l.P z.1) (l.P z.2) a

def measured (l : Law k μ K) (d : Diagram k J) (a : Array2 k J) (z : Ω × Ω) : ℂ :=
  d.measured (l.Z z.1) (l.Z z.2) (l.score z) a

theorem score_left (l : Law k μ K) {x : Ω} (hx : x ∉ l.region) (y : Ω) :
    l.score (x,y) = 0 := by
  ext i j
  simp [score,scorePair,l.S_off x hx]

theorem score_right (l : Law k μ K) {y : Ω} (hy : y ∉ l.region) (x : Ω) :
    l.score (x,y) = 0 := by
  ext i j
  simp [score,scorePair,l.S_off y hy]

theorem transfer [SFinite μ] (l : Law k μ K) (d : Diagram k J) (a : Array2 k J) :
    EqualMean (μ.prod μ) (fun z => (l.density z : ℂ) * l.response d a z)
      (fun z => ((k : ℂ)⁻¹)^3 * l.measured d a z) := by
  have he := EqualMean.scale (((k : ℂ)⁻¹)^3)
    (EqualMean.sum l.I (fun p hp =>
      EqualMean.sum Finset.univ (fun e _ =>
        EqualMean.sum Finset.univ (fun i _ =>
          EqualMean.sum Finset.univ (fun j _ =>
            EqualMean.scale (a e i j)
              ((l.ibp (d.first e) p hp i).prod (l.ibp (d.second e) p hp j)))))))
  refine he.congr ?_ ?_
  · intro z
    rw [density,Complex.ofReal_mul,response,Diagram.weighted_expand]
  · intro z
    rw [measured, score, Diagram.score_expand]

end Law
end QuantumSwitch.Accuracy.Lower.Frame
