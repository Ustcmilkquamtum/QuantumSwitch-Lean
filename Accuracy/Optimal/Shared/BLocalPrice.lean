import Accuracy.Optimal.Shared.BPrice.Bound
import Accuracy.Optimal.Shared.BPrice.Free

/-! # The three last-B local estimates in the physical model -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem b_local_price : Precision.BLocalPrice := by
  refine ⟨288,by norm_num,?_⟩
  intro k K q R inst inst' S C a
  constructor
  · intro F c e s v _ hv
    exact BPrice.single S C a c e s F (BPrice.local_grid S C a e s F) v hv
  · intro F c e s v _ hv
    exact BPrice.double S C a c e s F (BPrice.local_grid S C a e s F) v hv
  · intro c e s v _
    apply (BPrice.free S C a c e s v).trans
    apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
      (by positivity))
    rw [Setting.atX,Setting.panel_B]
    exact Finset.sum_nonneg fun _ _ => S.panel_nonneg C a s false 0 _

end QuantumSwitch.Accuracy.Optimal.Shared
