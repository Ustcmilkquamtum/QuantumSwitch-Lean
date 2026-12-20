import Specifications.Letter
import Paper.CommonDilation

/-! # Proofs of the four Letter specifications -/

namespace QuantumSwitch.Specifications

theorem exactSwitch : Letter.exactSwitch :=
  fun _ _ _ hd c => Paper.Exact.no_exact_switch hd c

theorem exactDilation : Letter.exactDilation :=
  fun _ _ hd E μ ⟨c,h⟩ => Paper.Exact.no_exact_dilation hd E μ c h

theorem approximateSwitch : Letter.approximateSwitch := Paper.theorem_two

theorem approximateDilation : Letter.approximateDilation := Paper.common_dilation.2

end QuantumSwitch.Specifications
