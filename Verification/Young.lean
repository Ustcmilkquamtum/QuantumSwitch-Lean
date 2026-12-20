import QuantumSwitch.Young.Trace
import QuantumSwitch.Young.Bell.Last
import Verification.Audit

open QuantumSwitch Young

run_cmd do
  for n in [``X_comm, ``Joint.interchange, ``Weight.no_turn, ``Weight.between,
    ``Weight.admissible, ``Admissible.content_bounds, ``sector_sum, ``sector_orthogonal,
    ``sector_perm, ``Weight.branch, ``restriction_X, ``map_orthogonal, ``map_X,
    ``Bell.J_isometry, ``Bell.J_offdiag, ``Bell.Γ_insert, ``Bell.row_bound,
    ``Bell.lastPort_eigen, ``Bell.lastPort_zero, ``gather, ``symmetrySpan_invariant,
    ``long_col, ``long_row, ``row_trace] do
    Verification.checkTheorem n
