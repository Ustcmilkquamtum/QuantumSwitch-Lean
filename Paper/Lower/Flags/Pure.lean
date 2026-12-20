import Paper.Lower.Flags.Reference
import Paper.Lower.Flags.Ensemble

/-!
# Pure input, Kraus amplitudes and a classical average over all masks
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

variable {X Y R I : Type}

def wave [Fintype X] (M : Matrix Y X ℂ) (z : R × X → ℂ) (x : R × Y) : ℂ :=
  ∑ i, z (x.1,i) * M x.2 i

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R] [Fintype I]

omit [Fintype R] [DecidableEq R] in
theorem reference_kraus (A : I → Matrix Y X ℂ) (z : R × X → ℂ) :
    withRef (MatrixMap.ofKraus A) z = ∑ i, rankOneMatrix (wave (A i) z) := by
  ext ⟨r,y⟩ ⟨s,t⟩
  simp only [withRef,Matrix.of_apply,MatrixMap.ofKraus,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.sum_apply,rankOneMatrix_apply,wave, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [star_mul,Complex.star_def]
  ring

omit [Fintype R] [DecidableEq R] in
theorem reference_average (p : I → ℝ) (A : I → MatrixMap X Y) (z : R × X → ℂ) :
    withRef (∑ i, (p i : ℂ) • A i) z = ∑ i, (p i : ℂ) • withRef (A i) z := by
  ext a b
  simp only [withRef,Matrix.of_apply, LinearMap.sum_apply,LinearMap.smul_apply,
    Matrix.sum_apply,Matrix.smul_apply]

theorem expected_average (p : I → ℝ) (A : I → MatrixMap X Y)
    (z : R × X → ℂ) (K : CMatrix (R × Y)) :
    expect (∑ i, (p i : ℂ) • A i) z K = ∑ i, p i * expect (A i) z K := by
  simp [expect,reference_average,Matrix.sum_mul,Matrix.trace_sum,
    Matrix.trace_smul]

section Comb

variable {n : ℕ} {T U L : Register} (c : Comb T U (L.tensor T) n)
  (G : Family T (T × T) n) (z : T × U → ℂ)

theorem wave_prepared (o : Records c) :
    wave (c.amp (fun i => G i (o.1 i)) o.2) z =
      fun x : T × L × T => prepared c G z (x.1,o.1,o.2,x.2) := by
  funext ⟨a,l,t⟩
  exact (prepared_apply c G z _ _ _ _).symm

theorem reference_component :
    withRef (c.run (fun i => MatrixMap.ofKraus (G i))) z =
      ∑ o : Records c, rankOneMatrix (fun x : T × L × T => prepared c G z (x.1,o.1,o.2,x.2)) := by
  rw [Comb.ofKraus_run,reference_kraus]
  exact Finset.sum_congr rfl fun o _ => congrArg rankOneMatrix (wave_prepared c G z o)

variable [Nonempty T] (ι : R ↪ T × T) (A B : Finset (Fin n)) (W V : Matrix (T × R) T ℂ)

omit [DecidableEq R] in
theorem output_entry (h : A ∪ B = Finset.univ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (a b u v : T) (l l' : L) :
    withRef (c.run (fun i => if i ∈ A then (mixed η h₀ h₁ W hw).map
      else (mixed η h₀ h₁ V hv).map)) z (a,l,b) (u,l',v) =
    ∑ s : Finset (Fin n), (prob η s : ℂ) * ∑ o,
      bvalue W V (F c ι (A \ s) (B \ s) (all T n).family z l o a b) *
      conj (bvalue W V (F c ι (A \ s) (B \ s) (all T n).family z l' o u v)) := by
  rw [ensemble c ι A B W V h hw hv η h₀ h₁,reference_average]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, F_value]
  refine Finset.sum_congr rfl fun s _ => congrArg ((prob η s:ℂ) * ·) ?_
  rw [reference_component c (filling ι (A \ s) (B \ s) (all T n).family W V) z]
  simp only [Matrix.sum_apply, rankOneMatrix_apply, Complex.star_def]

end Comb

end

end QuantumSwitch.Paper.Lower.Flags
