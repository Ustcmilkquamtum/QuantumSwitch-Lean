import QuantumSwitch.Stinespring.Applications.Learning.Lower
import QuantumSwitch.Stinespring.Applications.Learning.Kraus
import QuantumSwitch.Stinespring.Applications.Learning.Arbitrary
import QuantumSwitch.Stinespring.Applications.Petz.Exact
import QuantumSwitch.Stinespring.Applications.Counting.Readout
import QuantumSwitch.Stinespring.Visibility.FullBlock
import QuantumSwitch.Stinespring.Applications.Petz.Optimal
import QuantumSwitch.Stinespring.Applications.Counting.Angle
import QuantumSwitch.Stinespring.Applications.Counting.Moments
import QuantumSwitch.Stinespring.Applications.Shannon
import QuantumSwitch.Stinespring.Applications.Parallel
import QuantumSwitch.Stinespring.Applications.Projection
import QuantumSwitch.Stinespring.Applications.Extension

/-!
# Supplementary applications of access to a common dilation

Entry points for S4.A–E. The asymptotic rank and qubit bounds are reductions
from the quadratic switch lower bound. The matrix identities, one-query
recovery, and the two-query parallel protocol are unconditional. The module
`Paper.Applications` applies the proved quadratic bound to the reductions.
-/
