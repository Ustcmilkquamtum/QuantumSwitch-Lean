import Paper.Lower.Pattern.Fixed

/-!
# Fixed-pattern derivative insertions and overlap estimate

`F_hom`, `F_value` and `F_mixed` relate the polynomial to the purified
computation. `insert0` and `insert1` identify the two normalized derivative
vectors with sums of actual double-replacement tests. `fixed` compares their
overlap to the contributions with reversed time order and the residual mass
outside the two Young diagram cutoffs.
-/
