import QuantumSwitch.Channels.Hybrid
import QuantumSwitch.Channels.WireMaps

/-!
# A complete error estimate after a single subnormalized branch

Only one branch is approximated. Its subnormalized input may be
entangled with the external reference, so normalization is performed
after extending the branch by the identity.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {X Y Z R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R] {ε : ℝ}

theorem substate {A B : Channel X Y} (h : CompleteBound A B ε) (he : 0 ≤ ε)
    (ρ : CMatrix (X × R)) (hp : ρ.PosSemidef) (ht : ρ.trace.re ≤ 1) :
    1/2 * traceNorm ((A.prod (Channel.idChannel R)).map ρ -
      (B.prod (Channel.idChannel R)).map ρ) ≤ ε := by
  by_cases hz : ρ = 0
  · simpa [hz,traceNorm_zero] using he
  have hu := State.posSemidef_trace_pos_of_ne_zero hp hz
  let σ := State.normalizePSD ρ hp hu.ne'
  have hs : (ρ.trace.re:ℂ) • σ.matrix = ρ := by
    rw [Complex.coe_smul]
    exact smul_inv_smul₀ hu.ne' _
  have hu' := h R σ
  change 1/2 * traceNorm ((A.prod (Channel.idChannel R)).map σ.matrix -
    (B.prod (Channel.idChannel R)).map σ.matrix) ≤ ε at hu'
  conv_lhs =>
    rw [← hs]
  rw [map_smul,map_smul,← smul_sub,traceNorm_real_smul_eq hu.le,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hu' hu.le).trans (mul_le_of_le_one_left he ht)

theorem branch_error {A B : Channel X Y} {F G : Channel Z Y}
    (h : CompleteBound A B ε) (he : 0 ≤ ε) (T : MatrixMap Z X)
    (ht : MatrixMap.TraceNonincreasingCP T)
    (hm : ∀ ρ, F.map ρ - G.map ρ = A.map (T ρ) - B.map (T ρ)) :
    CompleteBound F G ε := by
  intro R _ _ σ
  let ρ := MatrixMap.kron T (Channel.idChannel R).map σ.matrix
  have hr := MatrixMap.traceNonincreasingCP_kron_id (a := R) ht
  have hd : ρ.trace.re ≤ 1 :=
    (hr.traceNonincreasing _ σ.pos).trans_eq σ.trace_re_eq_one
  have hh : (F.prod (Channel.idChannel R)).map σ.matrix -
      (G.prod (Channel.idChannel R)).map σ.matrix =
      (A.prod (Channel.idChannel R)).map ρ - (B.prod (Channel.idChannel R)).map ρ := by
    ext ⟨u,i⟩ ⟨v,j⟩
    simp only [Matrix.sub_apply,Wires.prod_id_entry]
    have hk : Wires.block ρ i j = T (Wires.block σ.matrix i j) := by
      ext x y
      exact MatrixMap.kron_idChannel_apply_slice T σ.matrix (x,i) (y,j)
    rw [hk,← Matrix.sub_apply,← Matrix.sub_apply,hm]
  change 1/2 * traceNorm ((F.prod (Channel.idChannel R)).map σ.matrix -
    (G.prod (Channel.idChannel R)).map σ.matrix) ≤ ε
  rw [hh]
  exact substate h he ρ (hr.mapsPositive _ σ.pos) hd

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
