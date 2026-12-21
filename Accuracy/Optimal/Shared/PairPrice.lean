import Accuracy.Optimal.Shared.Defect.Final

/-! # The scalar cost of a coincident U and B derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

theorem pair_price : Precision.PairPrice := by
  refine ⟨588,by norm_num,?_⟩
  intro k K q R inst inst' S C a F c e s v _ hv
  exact Defect.defect_past S C a c e s F v hv

end QuantumSwitch.Accuracy.Optimal.Shared
