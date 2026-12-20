import Accuracy.Lower.Past.Trajectory

/-!
# Summation over all visible output addresses
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} {s : Fin n} (C : Protocol k n)
  (b : Bit) (S : Mask) (ω : I s → Flag)

def gather (C : Protocol k n) (s : Fin n) : Address × Tail C s ≃ Output C s where
  toFun t := (t.2.1,t.2.2.1,Rare.display t.1 t.2.2.2)
  invFun u := ((u.2.2.1,u.2.2.2.1),u.1,u.2.1,u.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero k] (G : Experiment k r n)

def prefixCol (x : Head k s) (u : Address × Tail C s) : ℂ :=
  slice C s ω u.2 (piece (G.actual C) b S u.1) x

theorem prefixCol_eq (x : Head k s) (u : Address × Tail C s) :
    prefixCol C b S ω G x u = future C G.run.family b S ω x (gather C s u) := by
  rw [future,trajectory_apply]
  rfl

theorem prefixCol_overlap (x y : Head k s) :
    overlap (prefixCol C b S ω G x) (prefixCol C b S ω G y) =
    overlap (future C G.run.family b S ω x) (future C G.run.family b S ω y) := by
  unfold overlap
  rw [← (gather C s).sum_comp]
  exact Finset.sum_congr rfl fun u _ => by rw [prefixCol_eq,prefixCol_eq]

theorem prefixCol_pair (hω : ω (endAt s) = replace)
    (x y : Head k s) (i j : Fin k) :
    overlap (prefixCol C b S ω G (setY x i)) (prefixCol C b S ω G (setY y j)) =
    if i = j then overlap (prefixCol C b S ω G (setY x 0)) (prefixCol C b S ω G (setY y 0))
    else 0 := by
  rw [prefixCol_overlap,prefixCol_overlap,future_overlap C b S ω ω G hω hω]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
