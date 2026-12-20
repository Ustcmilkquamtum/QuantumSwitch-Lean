import Specifications.Letter
import Paper.CommonDilation

/-!
# Comparator input for the Letter

Load this in a fresh environment, separate from Specifications.ProvedLetter.
These proofs are closed, including the challenge side of the comparison.
-/

namespace QuantumSwitch.Specifications

theorem exactSwitch : Letter.exactSwitch := by
  intro d M N hd c h
  obtain ⟨q,hq⟩ := Paper.Exact.dimension_transfer (c := c) hd h
  exact Paper.Exact.no_qubit_exact q hq

theorem exactDilation : Letter.exactDilation := by
  rintro d q hd E μ ⟨p,h⟩
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let φ := basisVector (T := .dim d) (⟨0, by omega⟩ : Fin d)
  exact exactSwitch d q 1 hd _ (Paper.Exact.exact_of_zero (h.toSwitch φ))

theorem approximateSwitch : Letter.approximateSwitch :=
  ⟨Paper.Upper.uniform, fun _ => Paper.theta⟩

theorem approximateDilation : Letter.approximateDilation :=
  ⟨fun _ => Paper.dilation_lower, fun _ => Paper.dilation_theta⟩

end QuantumSwitch.Specifications
