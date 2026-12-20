import Paper.Exact.NormalForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# What the required Choi matrix implies (Supp. S2.C–D)

The three coefficients of the residual outer products can even be
arbitrary in this step. The SWITCH weight W is fixed. The polynomial
coefficient comparison gives W = 1 before division by the number of
pairs. For the physical average W = 1 / (M * N).
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open scoped Matrix ComplexConjugate

/-- A test of a rank-one Choi matrix, conjugating the first functional. -/
def test (F H : P →ₗ[ℂ] ℂ) (Z : P) : ℂ := conj (F Z) * H Z

variable {K : Type} [Fintype K]

/-- The full Choi identity for genuine unitary inputs. -/
def Target (G : K → Form P) (W : ℂ) : Prop :=
  ∀ U V : Q, Uᴴ * U = 1 → Vᴴ * V = 1 →
    ∃ a b c : ℂ, ∀ F H : P →ₗ[ℂ] ℂ,
      (∑ k, test F H (G k U V)) = W * test F H (switched U V) +
        a * test F H (common U) + b * test F H (common V) + c * test F H (common 1)

/-- A sum of squared absolute values vanishes only termwise. -/
theorem gram_zero (v : K → ℂ) (h : ∑ k, conj (v k) * v k = 0) (k : K) : v k = 0 := by
  have z : ∑ j, Complex.normSq (v j) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp only [Complex.normSq_eq_conj_mul_self]
    exact h
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (v j))).mp z k
      (Finset.mem_univ k))

private def supportSpace (U V : Q) : Submodule ℂ P where
  carrier := {Z | ∃ e b c l : ℂ,
    Z = e • switched U V + common (b • U + c • V + l • (1 : Q))}
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro A B ⟨e, b, c, l, rfl⟩ ⟨e', b', c', l', rfl⟩
    refine ⟨e + e', b + b', c + c', l + l', ?_⟩
    simp only [add_smul, map_add, add_comm, add_assoc, add_left_comm]
  smul_mem' := by
    rintro t A ⟨e, b, c, l, rfl⟩
    refine ⟨t * e, t * b, t * c, t * l, ?_⟩
    simp only [smul_add, map_add, map_smul, smul_smul]

namespace Target

variable {G : K → Form P} {W : ℂ} (h : Target G W)
include h

/-- Positivity of the actual process forces support of each individual
Kraus vector, also for degenerate or commuting inputs. -/
theorem supported (k : K) : Supported (G k) := by
  intro U V hU hV
  obtain ⟨a, b, c, hc⟩ := h U V hU hV
  change G k U V ∈ supportSpace U V
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro F hF
  have van := ((supportSpace U V).mem_dualAnnihilator F).mp hF
  have h1 := van (switched U V) ⟨1, 0, 0, 0, by simp⟩
  have h2 := van (common U) ⟨0, 1, 0, 0, by simp⟩
  have h3 := van (common V) ⟨0, 0, 1, 0, by simp⟩
  have h4 := van (common 1) ⟨0, 0, 0, 1, by simp⟩
  apply gram_zero (fun j => F (G j U V)) _ k
  simpa only [test, h1, h2, h3, h4, mul_zero, add_zero] using hc F F

theorem fixed : ∃ n : K → Coeff, ∀ k, (n k).represents (G k) := by
  exact Classical.axiomOfChoice fun k => (h.supported k).exists_coeff

variable {n : K → Coeff} (hn : ∀ k, (n k).represents (G k))
include hn

/-- The diagonal contraction fixes the total SWITCH weight. -/
theorem weight : ∑ k, conj (n k).e * (n k).e = W := by
  let U := axis 0
  let V := axis 1
  have hne : bracket U V ≠ 0 := bracket_axis_ne (by decide)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  obtain ⟨a, b, c, hc⟩ := h U V (axis_unitary _) (axis_unitary _)
  have hd (k : K) : difference (G k U V) = (n k).e • bracket U V := (hn k).diff _ _
  simpa [test, hd, hf] using hc (f.comp difference) (f.comp difference)

/-- Mixed control contraction for a noncommuting pair and any linear
functional of the common block. -/
theorem mixed {U V : Q} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hne : bracket U V ≠ 0)
    (g : Q →ₗ[ℂ] ℂ) :
    ∑ k, conj (n k).e * g (rest (G k) (n k).e U V) = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  obtain ⟨a, b, c, hc⟩ := h U V hU hV
  have hd (k : K) : difference (G k U V) = (n k).e • bracket U V := (hn k).diff _ _
  have hx : ∑ k, conj (n k).e * g (block 0 0 (G k U V)) = W * g (V * U) := by
    simpa [test, hd, hf] using hc (f.comp difference) (g.comp (block 0 0))
  simp only [rest_apply, map_sub, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    hx, ← mul_assoc, ← Finset.sum_mul, h.weight hn, sub_self]

private theorem mixed_at_probe {Y : Q} (hY : Probe Y)
    (hne : bracket (axis 0) Y ≠ 0) (hy : coord 0 Y = 0) :
    ∑ k, conj (n k).e * (n k).b Y = 0 := by
  obtain ⟨z, V, hV, rfl⟩ := hY
  have hz : z ≠ 0 := by
    intro h0
    exact hne (by simp [h0, bracket])
  have hvne : bracket (axis 0) V ≠ 0 := by
    intro hc
    exact hne (by simp only [bracket, smul_mul_assoc, mul_smul_comm,
      ← smul_sub]; rw [show axis 0 * V - V * axis 0 = 0 from hc, smul_zero])
  rw [map_smul, smul_eq_mul] at hy
  have hv := (mul_eq_zero.mp hy).resolve_left hz
  have hm := h.mixed hn (axis_unitary 0) hV hvne (coord 0)
  have hs (k : K) : coord 0 (rest (G k) (n k).e (axis 0) V) = (n k).b V := by
    rw [(hn k).rest_eq]
    simp [hv]
  simp only [hs] at hm
  simp only [map_smul, smul_eq_mul, mul_left_comm (conj _ : ℂ) z,
    ← Finset.mul_sum, hm, mul_zero]

/-- The identity value of b follows from linearity at two probes.
Their difference is I, so no limit is needed. -/
theorem mixed_identity : ∑ k, conj (n k).e * (n k).b 1 = 0 := by
  have hne : bracket (axis 0) (axis 1) ≠ 0 := bracket_axis_ne (by decide)
  have hne' : bracket (axis 0) (1 + axis 1) ≠ 0 := by
    simpa only [bracket_add_right, bracket_one, zero_add] using hne
  have h₁ := h.mixed_at_probe hn (probe_axis 1) hne (by simp)
  have h₂ := h.mixed_at_probe hn (probe_one_add 1) hne' (by simp)
  simpa only [map_add, mul_add, Finset.sum_add_distrib, h₁, add_zero] using h₂

end Target
end QuantumSwitch.Paper.Exact
