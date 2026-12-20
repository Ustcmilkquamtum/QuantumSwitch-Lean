import QuantumSwitch.Young.CornerTrace

/-! # The exact one-box partial trace, including zero-weight branches -/

open Equiv Matrix Finset
noncomputable section
namespace QuantumSwitch.Young.Compression

variable {n d i j : ℕ} {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {μ : YoungDiagram}

section Successor

variable {ρ : Perm (Fin (n+2)) →* Matrix F F ℂ} {σ : Perm (Fin (n+1)) →* Matrix E E ℂ}
  {h : UnitaryRep ρ} {k : UnitaryRep σ} (C : Compression h k d)

theorem block_resolvent_succ (hn : μ.card = n+1) (hd : μ.colLen 0 ≤ d) (hj : Down μ j) :
    ∑ i ∈ higher μ d, (node μ i - exitNode μ j)⁻¹ • (C.block (grow μ i) * sector k μ) =
      sector k μ := by
  let c := fun i => (node μ i - exitNode μ j)⁻¹
  let A := ∑ i ∈ higher μ d, c i • C.block (grow μ i)
  have hc (g) : Commute (A - 1) (σ g) := by
    unfold Commute SemiconjBy A
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      fun ν => (C.block_perm ν g).eq]
  have ht : A * pair k μ j = pair k μ j := by
    have he := C.swapBlock_sum hn hd j
    refine Eq.trans ?_ he
    unfold A
    rw [Matrix.sum_mul]
    refine sum_congr rfl (fun i hi => ?_)
    rw [Matrix.smul_mul,C.swapBlock_value ((mem_higher hd).mp hi) hj]
  have hz : (A - 1) * sector k μ * sector k.subgroup (shrink μ j) = 0 := by
    rw [Matrix.mul_assoc,← pair,Matrix.sub_mul, ht,Matrix.one_mul,sub_self]
  have he := descend k (μ := shrink μ j) (by have := (add_shrink hj).size; omega)
    (add_shrink hj) hc hz
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at he
  simpa only [A,c,Matrix.sum_mul,Matrix.smul_mul] using he

end Successor

variable {ρ : Perm (Fin (n+1)) →* Matrix F F ℂ} {σ : Perm (Fin n) →* Matrix E E ℂ}
  {h : UnitaryRep ρ} {k : UnitaryRep σ} (C : Compression h k d)

theorem block_resolvent (hn : μ.card = n) (hd : μ.colLen 0 ≤ d) (hj : Down μ j) :
    ∑ i ∈ higher μ d, (node μ i - exitNode μ j)⁻¹ • (C.block (grow μ i) * sector k μ) =
      sector k μ := by
  cases n with
  | zero => have := hj.lt.trans_le (colLen_le μ 0); omega
  | succ n => exact C.block_resolvent_succ hn hd hj

theorem transition (hn : μ.card = n) (hd : μ.colLen 0 ≤ d) (hi : Up μ i) :
    C.block (grow μ i) * sector k μ = upward d μ i • sector k μ := by
  let A := fun i => C.block (grow μ i) * sector k μ - upward d μ i • sector k μ
  have ha : ∑ i ∈ higher μ d, A i = 0 := by
    simp only [A,sum_sub_distrib,← sum_smul,upward_sum, C.block_sum hn hd,sub_self]
  have hb (j) (hj : j ∈ lower μ d) :
      ∑ i ∈ higher μ d, (node μ i - exitNode μ j)⁻¹ • A i = 0 := by
    have hj' := (mem_lower hd).mp hj
    simp only [A,smul_sub,smul_smul,sum_sub_distrib,← sum_smul,upward_resolvent hd hj',
      C.block_resolvent hn hd hj',one_smul,sub_self]
  exact sub_eq_zero.mp (cauchy_zero (node_injective μ) (exitNode_injective μ).injOn
    (fun i _ j hj => ((mem_lower hd).mp hj).disjoint i) (corner_card hd)
    A ha hb i ((mem_higher hd).mpr hi))

end QuantumSwitch.Young.Compression
