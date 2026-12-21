import Accuracy.Optimal.Directional.Marks

/-!
# Simultaneous bounds for all X directions

Both controlling operators act on the untouched tape alone. They are
independent of the designated D register, of the Kraus family, and of
the outcome. The signed operator has an additional second moment.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open Double

def Uniform {X : Register} (f : Tape k n × X → ℂ) (c d : Bit) (L H : ℝ) : Prop :=
  ∃ P Q : CMatrix (Tape k n), 0 ≤ P ∧ 0 ≤ Q ∧
    (∀ v : Fin k → ℂ, weight v = 1 → B n d v ≤ Q ⊗ₖ (1 : CMatrix (Fin k))) ∧
    (∀ x v : Fin k → ℂ, weight x = 1 → weight v = 1 →
      (C n c d x v)ᴴ * C n c d x v ≤ P ⊗ₖ (1 : CMatrix (Fin k))) ∧
    Signed.price (density f) P ≤ H * (1+L/k) ∧
    Signed.price (density f) Q ≤ H * (1+L/k) ∧
    Signed.price (density f) (P^2) ≤ H * (1+L/k)^2

variable [NeZero k] {L A b : ℝ} {c d : Bit} {P : Chain k q} {U : Basis k}

theorem Paid.uniform (h : Paid P U A (angle k L b)) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hb : 0 < b) (hb' : b ≤ 1/2) (i : Fin (q+1)) (hcd : c ≠ d) :
    Uniform (X := P.X i) (P.state U i) c d L (budgetFactor A b + 1) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have ht : (angle k L b)^2 < 1 := (Signed.tune hk hL hb hb').2.2.1
  have hp := prefix_density (X := P.X i) (P.state U i)
  obtain ⟨M,hm,mc,ms,mf⟩ :=
    (h.moment ht i).envelope hp (h.trace i) hL hA hb hb' hcd
  let s := (sieve k d).words i.val
  obtain ⟨N,hn,nc,_,nf⟩ := (h.source_moment ht i d).envelope
    (s.push_positive hp) ((s.push_trace _).le.trans (h.trace i)) hL hA hb hb' hcd
  refine ⟨M,s.pull N,hm,s.pull_positive hn,?_,?_,mf,?_,?_⟩
  · intro v hv
    rw [B_axes _ _ hv,← positive_as_square _ _ hcd,← Shadow.pull_tensor]
    exact Shadow.pull_mono _ (nc _)
  · intro x v hx hv
    rw [C_axes _ hcd hx hv]
    exact mc _
  · rw [← Shadow.charge]
    exact nf
  · rw [hm.posSemidef.isHermitian.eq] at ms
    rw [sq M]
    exact ms.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg _))

end QuantumSwitch.Accuracy.Optimal.Directional
