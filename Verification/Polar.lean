import QuantumSwitch.Gaussian.Comparison
import QuantumSwitch.Gaussian.MeanCap
import Verification.Audit

/-! # Polar comparison in S3.5 and the random operator bounds in S3.6 and S3.8 -/

open QuantumSwitch.Gaussian

run_cmd do
  for n in [``left_rotate,``right_rotate,``factorization,
    ``polar_preserving,``twoPolar_preserving,``radiusMat_right,
    ``meanRadius_scalar,``fourth,``mean_raw4,
    ``quartic_nonneg,``polar_mean,``weighted_integral,
    ``weighted_sq,``polar_comparison,``adjoint_tail,
    ``regular_of_lower,``radius_tail,``transfer,
    ``mix_tail,``row_tail,``mean_block_bound,
    ``scalar_bound,``test_expand,``test_length,
    ``rotated_tail,``cap_transfer,``cap_tail,
    ``mean_cap_bound,``orbit_bounds] do
    Verification.checkTheorem n
