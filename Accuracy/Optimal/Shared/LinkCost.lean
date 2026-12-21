import Accuracy.Optimal.Shared.Link.Amplitude
import Accuracy.Optimal.Shared.Link.Integration
import Accuracy.Optimal.Shared.Link.Pulse
import Accuracy.Optimal.Shared.MixedBound

/-!
# Link cost for the full adaptive capture

We condition on all frames except the one link used in each summand.
This charges the degree of the actual adaptive product, so occurrences
of a shared link are differentiated together.
-/

open Matrix QIT Function MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Precision Precision.World Precision.Film

namespace Link

variable {k K n : ℕ} [NeZero k] [NeZero K] {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  {C : Precision.Circuit k K n} (S : Capture C X) (p : Trial K)
  {G : Geometry k} {O : Angles k K} {z : ℝ} {c d : Bit}

theorem tagged_cost (a : Tag K) (hz : 0 ≤ z) (hG : Prior.Allowed O z G) (h : c ≠ d)
    (M : Matrix (Fin k × Y) (WireOut k K × Capture.Hidden k X) ℂ) :
    (tagged (S.wave G O p) c d G O M a).mass ≤
      ((n:ℝ) * (z/k))^2 * (act M (S.wave G O p).field).mass := by
  obtain ⟨hp,hr⟩ := coeff_bound hG a h
  apply mass_at (T a)
  intro w
  simp only [tagged_derivative]
  exact mixed_bound_sq (coeffs G O a c d) (div_nonneg hz (by positivity)) hp hr
    (f:=fun V => act M (S.wave G O p).field (update w (T a) V)) (slice_entry w a G O S p M)

end Link

theorem link_cost (K : ℕ) [NeZero K] : Precision.LinkCost K := by
  have hk : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr (NeZero.pos K)
  refine ⟨4*(K:ℝ)^4,one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hk),?_⟩
  intro k _ q z hz C X Y _ _ _ S p G O hG c d h M
  rw [Link.sliced_eq]
  refine (Link.mass_add_bound (fun a => Link.tagged_cost S p a hz hG h M)).trans_eq ?_
  simp only [Tag,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

end QuantumSwitch.Accuracy.Optimal.Shared
