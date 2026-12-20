import Paper.Lower.Bell
import Verification.Audit

open QuantumSwitch Young Young.Bell QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- At one port there is only the empty input diagram. -/
example (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] :
    (assembly T 0)ᴴ * assembly T 0 = 1 := by
  apply extend_last (T := T) (n := 0) gram_action (fun _ => Commute.one_left _)
  rw [gram_last,X_first _ (i := Fin.last 0) rfl,smul_zero,add_zero]

run_cmd do
  for n in [``occupied_spec,``induced_unitary,``arm_J,``assembly_output,``gram_last,
    ``edge_zero,``gram_edge,``gram_reduces,``gram_bounds,``assembly_norm_sq,
    ``window_reduces,``window_norm,``Paper.Lower.output_sector,``Paper.Lower.bell_insertion] do
    Verification.checkTheorem n
