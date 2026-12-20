import Paper.Lower.Reverse.Transfer
import Paper.Lower.Reverse.Sites

/-!
# The three Bell tests and an optional final control readout
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T G : Type} [Fintype T] [DecidableEq T]

/-- Match the untouched reference against the recorded input at p. -/
abbrev P (p : Fin n) : Module.End ℂ (Wave n T G) := link ref (stored p)

/-- Match the retained half at p against the recorded input at t. -/
abbrev Q (p t : Fin n) : Module.End ℂ (Wave n T G) := link (half p) (stored t)

/-- Match the retained half at t against the target output. -/
abbrev R (t : Fin n) : Module.End ℂ (Wave n T G) := link (half t) target

variable {p t j : Fin n}

theorem QP (h : t ≠ j) (p : Fin n) (v : Wave n T G) :
    Q p t (P j v) = P j (Q p t v) :=
  link_comm (by simp [half, ref]) (by simp [half, stored]) (by simp [stored, ref])
    (by simp [stored, h]) _

theorem RP (j t : Fin n) (v : Wave n T G) :
    R t (P j v) = P j (R t v) :=
  link_comm (by simp [half, ref]) (by simp [half, stored]) (by simp [target, ref])
    (by simp [stored, target]) _

theorem QR (h : p ≠ t) (v : Wave n T G) :
    Q p t (R t v) = R t (Q p t v) :=
  link_comm (by simp [half, h]) (by simp [half, target]) (by simp [stored, half])
    (by simp [stored, target]) _

variable [Fintype G]

theorem P_proj (p : Fin n) : Projector (P p : Module.End ℂ (Wave n T G)) :=
  link_projector (by simp [ref, stored])

theorem Q_proj (p t : Fin n) : Projector (Q p t : Module.End ℂ (Wave n T G)) :=
  link_projector (by simp [half, stored])

theorem R_proj (t : Fin n) : Projector (R t : Module.End ℂ (Wave n T G)) :=
  link_projector (by simp [half, target])

theorem P_transfer (h : j ≠ p) {v : Wave n T G} (hv : P j v = v) :
    weight (P p v) = (Fintype.card T : ℝ)⁻¹ ^ 2 * weight v :=
  link_transfer (by simp [ref, stored]) (by simp [ref, stored]) (by simp [stored, h]) hv

section Comb

variable {D X L : Register} (c : Comb D X (L.tensor D) n)

/-- Φ_RXₚ Φ_YₚXₜ Φ_YₜT, with all discarded records still present. -/
def test (p t : Fin n) (v : History c) : History c :=
  (pack c).symm (Q p t (R t (P p (pack c v))))

theorem test_weight (p t : Fin n) (v : History c) :
    weight (test c p t v) = weight (Q p t (R t (P p (pack c v)))) :=
  unpack_weight _ _

/-- An optional projection of the final control register onto one basis value. -/
def control (l : L) (v : History c) : History c :=
  fun z => if z.2.2.2.1 = l then v z else 0

theorem control_weight (l : L) (v : History c) :
    weight (control c l v) ≤ weight v := by
  apply Finset.sum_le_sum
  intro z _
  by_cases h : z.2.2.2.1 = l <;> simp [control, h]

end Comb

end

end QuantumSwitch.Paper.Lower.Reverse
