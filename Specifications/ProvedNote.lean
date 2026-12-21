import Specifications.Note
import Accuracy.Blocks.Theorem
import Accuracy.Allocation.Theorem
import Accuracy.Separation.Ratio
import Accuracy.Lower.Sharp.Theorem
import Accuracy.Optimal.Theorem

/-! # Proofs of the Drafts 2 and 3 specifications -/

open QuantumSwitch.Accuracy
namespace QuantumSwitch.Specifications

theorem oneQuery : Note.oneQuery := OneQuery.uniform

theorem twoBlocks : Note.twoBlocks := by
  refine ⟨Blocks.circuit, ?_⟩
  intro T hd ε hε he
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,hm,hAB,hBA⟩ := Blocks.both hd hε
  exact ⟨m,(Nat.cast_le.mpr hm).trans (Upper.budget_bound hd hε (by linarith)),hAB,hBA⟩

theorem allocation : Note.allocation := ⟨Allocation.allocation, Allocation.bounded⟩

theorem twoSided : Note.twoSided := by
  obtain ⟨C,hC,L₀,hL₀,h⟩ := TwoSided.two_sided
  refine ⟨⟨C,hC,L₀,hL₀,?_⟩, TwoSided.uniform⟩
  intro T hd L hL
  obtain ⟨m,n,hcost,c,⟨a,b,d,_,_,_,horder⟩,hsim⟩ := h T hd L hL
  exact ⟨m,n+(n+1),hcost,c,a++b++d,horder,hsim⟩

theorem mixed : Note.mixed := by
  refine ⟨Lower.Sharp.qubitConstant,Lower.Sharp.qubitConstant_pos,?_⟩
  intro d M N hd ε hε he c h
  exact Lower.Sharp.mixed_response_lower hd h hε.le he

theorem frame : Note.frame := Lower.Frame.frame_bound

theorem rare : Note.rare := Lower.Rare.rare_bound

theorem separation : Note.separation := by
  obtain ⟨b,hb,h⟩ := Separation.switch_bounds
  exact ⟨oneQuery,⟨b,TwoSided.uniformConstant,hb,TwoSided.uniformConstant_pos,h⟩,
    Separation.fixed_dimension,Separation.uniform_ratio⟩

theorem uniformLower : Note.uniformLower := Optimal.uniform_lower

theorem optimalCost : Note.optimalCost := Optimal.optimal_cost

theorem pointwiseRatio : Note.pointwiseRatio := Optimal.pointwise_ratio

theorem optimalSeparation : Note.optimalSeparation :=
  ⟨oneQuery,optimalCost,pointwiseRatio,Optimal.supremum_ratio⟩

end QuantumSwitch.Specifications
