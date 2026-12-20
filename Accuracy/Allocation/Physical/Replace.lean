import Accuracy.Allocation.Physical.Return

/-!
# Replacing the data insertion by a reset at the cut

The trace-preserving continuation is contracted before the state at
the cut is changed. The normalized trace over the unused reference is
retained explicitly.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {Z : CMatrix (Pair I)}
  (C : Layout I T) (G : Tracks I T)

theorem bell_sq (I : Type) [Fintype I] :
    star (bellScale I) * bellScale I = (Fintype.card I:ℂ)⁻¹ := by
  rw [bellScale,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    ← _root_.mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem inserted_join (x : G.J) (j : (G.get x).back.J) (i : I) (b c : Color)
    (w : (G.get x).front.letters) (v : ((G.get x).back.get j).letters) (k : T.controlled) :
    inserted C (record G Z) b c ⟨x,j⟩ (i,join w v) k =
      bellScale I * ((G.get x).forward Z j v * (G.get x).fed Z (C.D c i) C.s w) k (b,C.s) := by
  change bellScale I * ((G.get x).operator Z 1 1 j (join w v)
    (Matrix.single (C.D c i) C.s 1)) k (b,C.s) = _
  rw [Stop.operator_join]
  rfl

theorem replacement_join (x : G.J) (j : (G.get x).back.J) (b : Color)
    (w : (G.get x).front.letters) (v : ((G.get x).back.get j).letters) (k : T.controlled) :
    replacement C (record G Z) b ⟨x,j⟩ (join w v) k =
      ((G.get x).forward Z j v * (G.get x).fed Z C.s C.s w) k (b,C.s) := by
  change ((G.get x).operator Z 1 1 j (join w v) (Matrix.single C.s C.s 1)) k (b,C.s) = _
  rw [Stop.operator_join]
  rfl

theorem insert_contract (x : G.J) (hs : (G.get x).back.Sound) (hz : ‖Z‖ ≤ 1/2)
    (b c : Color) (i i' : I) (w w' : (G.get x).front.letters) :
    (∑ j : (G.get x).back.J, ∑ v : ((G.get x).back.get j).letters, ∑ k,
      star (inserted C (record G Z) b c ⟨x,j⟩ (i,join w v) k) *
        inserted C (record G Z) b c ⟨x,j⟩ (i',join w' v) k) =
    if i = i' then
      (Fintype.card I:ℂ)⁻¹ *
        ∑ j : (G.get x).back.J, ∑ v : ((G.get x).back.get j).letters, ∑ k,
          star (replacement C (record G Z) b ⟨x,j⟩ (join w v) k) *
            replacement C (record G Z) b ⟨x,j⟩ (join w' v) k
    else 0 := by
  have eq (z z' : ℂ) :
      star (bellScale I * z) * (bellScale I * z') =
        (Fintype.card I:ℂ)⁻¹ * (star z * z') := by
    rw [star_mul,← bell_sq]; ring
  simp only [inserted_join,replacement_join,eq,← Finset.mul_sum]
  rw [Stop.contraction (P := G.get x) hs hz,Stop.contraction (P := G.get x) hs hz,
    Stop.fed_dot]
  by_cases h : i = i' <;> simp [data_inj,h]

theorem cut_identity {M : ℕ} (hv : G.Each fun P => P.Valid M) (hz : ‖Z‖ ≤ 1/2)
    (B : ∀ r : ℕ, CMatrix (I × Words r (Letter I))) (b c : Color) :
    (∑ j, (extend ((archive G).u j) (B ((archive G).r j)) * inserted C (record G Z) b c j *
      (inserted C (record G Z) b c j)ᴴ).trace) =
    ∑ j, (averaged (extend ((archive G).u j) (B ((archive G).r j))) *
      replacement C (record G Z) b j * (replacement C (record G Z) b j)ᴴ).trace := by
  rw [archive_sum,archive_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [extension_trace,average_trace,archive]
  rw [move4]
  conv => rhs; rw [move3]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [insert_contract C G x (hv x).sound hz,ite_eq_left rfl]
    ring
  · intro d _ hd
    rw [insert_contract C G x (hv x).sound hz,ite_eq_right hd.symm,mul_zero]
  · simp

end QuantumSwitch.Accuracy.Allocation.Physical
