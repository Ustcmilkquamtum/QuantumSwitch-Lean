import Paper.Lower.Flags.Average
import Paper.Lower.Flags.Signal

/-!
# Replacement patterns in the lower-bound experiment

`Flags.schedule` fixes a common pair of disjoint slot lists across all
input channels.  `Flags.lower` and `Flags.observed` give a lower bound
and a coherent-amplitude expansion for the same physical expectation.
`Flags.both_average` controls both reverse orders with their exact
replacement weights.
-/
