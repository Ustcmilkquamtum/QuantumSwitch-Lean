import Paper.Lower.Flags.Average

/-!
# Normalisation of the evaluated control component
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

variable {n : ℕ} {T X L : Register} {R : Type} [Fintype R]
  (c : Comb T X (L.tensor T) n) (l : L)

theorem component (v : History c) :
    weight (control c l v) = ∑ o : Records c, ∑ a, ∑ b, ‖v (a,o.1,o.2,l,b)‖ ^ 2 := by
  simp [weight, Reverse.control, Fintype.sum_prod_type, apply_ite, ite_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp

variable [Nonempty T] (ι : R ↪ T × T) (A B : Finset (Fin n)) (z : T × X → ℂ)
    (W V : Matrix (T × R) T ℂ)

theorem bounded (s : Finset (Fin n)) (hz : weight z = 1)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    ∑ o, ∑ a, ∑ b,
      ‖bvalue W V (F c ι (A \ s) (B \ s) (all T n).family z l o a b)‖^2 ≤ 1 := by
  have h := control_weight c l (prepared c (basis A B ι W V s hw hv).family z)
  rw [component,prepared_weight,hz] at h
  simp only [F_value]
  exact h

end

end QuantumSwitch.Paper.Lower.Flags
