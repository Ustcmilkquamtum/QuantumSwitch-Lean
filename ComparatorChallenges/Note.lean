import Specifications.Note
import Accuracy.Blocks.Theorem
import Accuracy.Allocation.Theorem
import Accuracy.Separation.Ratio
import Accuracy.Optimal.Consequences
import Accuracy.Optimal.Moderate.Result
import Accuracy.Optimal.Precision.Result

/-!
# Comparator input for Drafts 2 and 3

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

/- Reassemble the two ranges with the earlier frame and mixed
   witnesses. This side shares the estimates of the two experiments. -/
theorem uniformLower : Note.uniformLower := by
  refine Optimal.combine ?_ ?_ Optimal.Moderate.estimate Optimal.Precision.estimate
  · obtain ⟨a,ha,h⟩ := mixed
    refine ⟨4*a,by positivity,?_⟩
    intro d M N ε hd hε hu c hc
    have ht := mul_nonneg (sq_nonneg ((M : ℝ)-N))
      (by positivity : 0 ≤ ((M : ℝ)+N)*ε)
    rw [Nat.cast_add]
    linarith only [h d M N hd ε hε hu c hc,ht]
  · obtain ⟨b,hb,h⟩ := frame
    refine ⟨b,hb,2,?_⟩
    intro d M N ε hd hε hu c hc
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le).trans (h d hd ε hε hu c hc)

theorem optimalCost : Note.optimalCost := by
  obtain ⟨b,hb,h⟩ := Optimal.UniformLower.bounds uniformLower
  exact ⟨b,TwoSided.uniformConstant,hb,TwoSided.uniformConstant_pos,
    fun d ε hε hu => h d ε hε hu⟩

theorem pointwiseRatio : Note.pointwiseRatio := by
  obtain ⟨a,b,ha,hb,h⟩ := Optimal.UniformLower.pointwise uniformLower
  exact ⟨a,b,ha,hb,fun d ε hε hu => h d ε hε hu⟩

theorem optimalSeparation : Note.optimalSeparation := by
  refine ⟨oneQuery,optimalCost,pointwiseRatio,?_⟩
  exact Optimal.UniformLower.supremum uniformLower

end QuantumSwitch.Specifications
