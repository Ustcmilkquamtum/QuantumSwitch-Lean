import Paper.Lower.Flags.Amplitudes

/-!
# The noisy simulation as an average of polynomial inner products
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

open QuantumSwitch.Haar (StiefelArray)

variable {n : ℕ} {T X : Register} {R : Type} [Fintype R]
  (c : Comb T X T.controlled n) (ι : R ↪ T × T) (A B : Finset (Fin n))
  (G : Family T (T × T) n) (z : T × X → ℂ) (W V : StiefelArray T R)

theorem prepared_pick (o : Records c) (b : Fin 2) :
    pick (fun x => prepared c (filling ι A B G W V) z (x.1,o.1,o.2,x.2)) b =
      Haar.ket W V (F c ι A B G z b o) := by
  funext ⟨a,t⟩
  exact (F_value c ι A B G z b W V o a t).symm

theorem observed_pattern :
    expect (c.run (fun i => MatrixMap.ofKraus (filling ι A B G W V i))) z (observable W V) =
      2 * (∑ o, ∑ i, ∑ j,
        conj (v1 (F c ι A B G z 1) W V o i j) * v0 (F c ι A B G z 0) W V o i j).re := by
  rw [expect,reference_component c (filling ι A B G W V) z,Matrix.sum_mul,Matrix.trace_sum,
    Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [observable_pure,prepared_pick c ι A B G z W V o 1, prepared_pick c ι A B G z W V o 0]
  simp only [overlap,Fintype.sum_prod_type,v1_entry,v0_entry]

theorem observed [Nonempty T] (h : A ∪ B = Finset.univ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    expect (c.run (fun i => if i ∈ A then (mixed η h₀ h₁ W hw).map
      else (mixed η h₀ h₁ V hv).map)) z (observable W V) =
    2 * ∑ s : Finset (Fin n), prob η s * (∑ o, ∑ i, ∑ j,
      conj (v1 (F c ι (A \ s) (B \ s) (all T n).family z 1) W V o i j) *
        v0 (F c ι (A \ s) (B \ s) (all T n).family z 0) W V o i j).re := by
  rw [ensemble c ι A B W V h hw hv η h₀ h₁,expected_average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [observed_pattern c ι (A \ s) (B \ s) (all T n).family z W V, mul_left_comm]

end

end QuantumSwitch.Paper.Lower.Flags
