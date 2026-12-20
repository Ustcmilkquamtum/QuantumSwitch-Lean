import QuantumSwitch.Haar.Band
import QuantumSwitch.Haar.Projection
import QuantumSwitch.Haar.Bernstein
import Verification.Audit

open QuantumSwitch.Haar

/-- No derivative term survives in a negative degree. -/
example {E K : Type} [Fintype E] [Nonempty E] [DecidableEq E] [Fintype K] [DecidableEq K]
    (ι : K ↪ E) (hgap : Fintype.card K < Fintype.card E)
    (f : K → E → Poly E K) (hf : ∀ i a, (f i a).IsHomogeneous 0) :
    gap E K * mass (contraction ι f) ≤ ∑ i, ∑ a, mass (evaluate ι (f i a)) := by
  obtain ⟨p,_,hz,_,hr⟩ := conjugate_projection ι hgap hf
  rw [hz rfl] at hr
  simpa only [gap,mass,evaluate,map_zero,sub_zero] using hr

run_cmd do
  for n in [``D_adjoint,``R_mon,``casimir_mon,``casimir_schur,``Model.ip_casimir,
    ``split_levels,``level_orthogonal,``append_zero,``branch_band,``mul_band,
    ``coordinate_adjoint,``adjoint_block,``projected_block,``derivative_band,``level_adjoint,
    ``bernstein_band,``bernstein_phase,``gap_bound,``contraction_energy,``energy_slice,
    ``replacement_pos,``sweep_packet,``resolved_contraction,``conjugate_projection] do
    Verification.checkTheorem n
