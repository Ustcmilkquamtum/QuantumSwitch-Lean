import Accuracy.Allocation.Physical.Selected

/-! # A subfamily of histories in the tilted experiment -/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

variable {I : Type} [Fintype I] [DecidableEq I] {H : History} {T : Register}
    {M N : ℕ}

def slotKraus (Q : SlotsMap I T H) {U : Type} (K : U → CMatrix T)
    (z : Σ j : H.J, H.P I j × U) := Q z.1 z.2.1 (K z.2.2)

def Subrealizes (c : SwitchCircuit T M N) (A : Channel T T) (Q : SlotsMap I T H) : Prop :=
  ∀ {U : Type} [Fintype U] (K : U → CMatrix T),
    MatrixMap.IsCompletelyPositive (selected c A.map (MatrixMap.ofKraus K) -
      MatrixMap.ofKraus (slotKraus Q K))

end QuantumSwitch.Accuracy.Allocation.Physical
