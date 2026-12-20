import Specifications.Note
import Accuracy.Blocks.Theorem
import Accuracy.Allocation.Theorem
import Accuracy.Separation.Ratio

/-!
# Comparator input for Draft 2

Only one side is loaded at a time. In particular the product bound uses
the tilted-history calculation here, and the mixed bound uses the first
qubit proof. The public witnesses use the factorial moment calculation
and the sharp mixed derivative, respectively.
-/

open QuantumSwitch.Accuracy
namespace QuantumSwitch.Specifications

theorem oneQuery : Note.oneQuery := by
  obtain ⟨b,hb,h⟩ := OneQuery.uniform
  exact ⟨b,hb,fun T _ hd ε hε he => h T hd ε hε he⟩

theorem twoBlocks : Note.twoBlocks := by
  constructor
  · exact Blocks.circuit
  · intro T hd ε hε he
    have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m,hm,hs⟩ := Blocks.both hd hε
    exact ⟨m,le_trans (Nat.cast_le.mpr hm) (Upper.budget_bound hd hε (by linarith)),hs⟩

theorem allocation : Note.allocation :=
  ⟨Allocation.product_of Allocation.experiments_tilted, Allocation.bounded⟩

open TwoSided in
theorem twoSided : Note.twoSided := by
  refine ⟨⟨upperConstant,upperConstant_pos,threshold,
    lt_of_lt_of_le (by norm_num) threshold_ge,?_⟩,uniform⟩
  intro T hd L hL
  obtain ⟨m,n,_,_,_,hb,c,⟨a,b,d,_,_,_,ho⟩,he⟩ := fixed_length T hd hL
  exact ⟨m,n+(n+1),hb,c,a++b++d,ho,he⟩

theorem mixed : Note.mixed := by
  refine ⟨Lower.qubitConstant,Lower.qubitConstant_pos,?_⟩
  intro d M N hd ε hε he c h
  exact Lower.mixed_response_lower hd h hε.le he

theorem frame : Note.frame := Lower.Frame.power_of_fixed Lower.Frame.fixed_quarter

theorem rare : Note.rare := Lower.Rare.quartic_bound.power

theorem separation : Note.separation := by
  refine ⟨oneQuery,?_,Separation.fixed_dimension,Separation.uniform_ratio⟩
  obtain ⟨b,hb,h⟩ := Separation.switch_bounds
  exact ⟨b,TwoSided.uniformConstant,hb,TwoSided.uniformConstant_pos,
    fun d ε hε he => h d ε hε he⟩

end QuantumSwitch.Specifications
