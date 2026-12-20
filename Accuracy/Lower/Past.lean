import Accuracy.Lower.Past.Centered
import Accuracy.Lower.Past.Cut
import Accuracy.Lower.Past.Reverse

/-!
# Local purification at a replacement time

`Rare.Past.local_purification` permits independent bra and ket histories.
`Rare.Past.centered` sums over the full physical future, including every
visible address, to kill an operator with zero partial trace on that time's
replacement output.
`Rare.Past.reverse` bounds the sum of all reverse-time triple Bell tests
on retained patterns using the causal inequality just once.
-/
