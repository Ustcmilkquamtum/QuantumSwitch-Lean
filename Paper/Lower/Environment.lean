import Paper.Lower.Environment.Window
import Paper.Lower.Environment.Disjoint

/-!
# Deterministic environment cutoff in S3.8

The hypotheses `RowBound` and `ColumnBound` concern one fixed isometry.
The theorems `row_tail`, `column_tail` and `window_loss` then apply to every
finite chronological comb, with unrestricted slot isometries at other times.
The probabilistic estimates for the two hypotheses are separate.
-/
