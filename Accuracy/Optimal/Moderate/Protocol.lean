import Accuracy.Optimal.Moderate.Chain
import Accuracy.Lower.Frame.ProtocolBound

/-! # The common purified schedule and its two possible logical orders -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {d k n M N q : ℕ} [NeZero k] {ε p : ℝ}

/-- All slots, including calls on auxiliary inputs, have a private record. -/
def fills (p : ℝ) (A B : Location k n) : Fills k n :=
  fun s => if s ∈ B.slots then query B.G.L p B.V else query A.G.L p A.V

def base (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n) :
    Base (Wire k) (Private k) n where
  family := fills p A B
  iso s := by
    by_cases hs : s ∈ B.slots
    · simp only [fills, ite_eq_left hs]
      exact query_isometry B.G hp hu B.V
    · simp only [fills, ite_eq_right hs]
      exact query_isometry A.G hp hu A.V

theorem fills_swap (p : ℝ) {A B : Location k n} (hd : Disjoint A.slots B.slots)
    (hc : A.slots ∪ B.slots = Finset.univ) : fills p A B = fills p B A := by
  funext s
  have hs := Finset.mem_union.mp (hc.symm ▸ Finset.mem_univ s : s ∈ A.slots ∪ B.slots)
  rcases hs with h | h
  · simp [fills,h,Finset.disjoint_left.mp hd h]
  · simp [fills,h,Finset.disjoint_left.mp hd.symm h]

def branch (b : Bit) (A B : Location k n) : Location k n := if b = 0 then B else A

def full (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) : State C :=
  trajectory C (fills p A B) b c

def stripped (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) : State C :=
  compress C b (branch b A B).V c (full C p A B b c)

theorem full_weight (C : Protocol k n) (hp : 0 ≤ p) (hu : p ≤ 1)
    (A B : Location k n) (b c : Bit) : weight (full C p A B b c) = 1 :=
  trajectory_weight C (base hp hu A B) b c

theorem stripped_packed (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) :
    stripped C p A B b c =
      packed C (readPair (physicalKraus C (fills p A B)) b (branch b A B).V c) :=
  compressed_packed C (fills p A B) b (branch b A B).V c

def Correct (C : Protocol k n) (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n)
    (ε : ℝ) : Prop :=
  ∃ Φ : Channel (Visible k) (Visible k),
    Φ.map = MatrixMap.ofKraus (physicalKraus C (fills p A B)) ∧
    CompleteBound Φ (qSwitch (channel A.G hp hu A.V) (channel B.G hp hu B.V)) ε

theorem correct_of_alternating {C : Protocol k n} (h : AlternatingSimulation C ε)
    (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Geometry k) (U V : Basis k) :
    Correct C hp hu ((placed (firstSlots n) A).frame U)
      ((placed (lastSlots n) B).frame V) ε := by
  obtain ⟨Φ,hΦ,he⟩ := h (channel A hp hu U) (channel B hp hu V)
  refine ⟨Φ,?_,he⟩
  rw [hΦ,← physical_map]
  congr 1
  funext j
  by_cases hj : j.val % 2 = 0
  · have hn : j ∉ ((placed (lastSlots n) B).frame V).slots := by
      simp [placed,Location.frame,lastSlots,hj]
    rw [Comb.alternating,ite_eq_left hj, fills,ite_eq_right hn]
    rfl
  · have hn : j ∈ ((placed (lastSlots n) B).frame V).slots := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [Comb.alternating,ite_eq_right hj,fills,ite_eq_left hn]
    rfl

/-- A single comb suffices for every p and all choices of the metric and frame. -/
theorem schedule (hk : 8*k ≤ d) (hq : M + N ≤ q) {c : SwitchCircuit (.dim d) M N}
    (h : c.Simulates ε) :
    ∃ C : Protocol k (2*q), AlternatingSimulation C ε := by
  obtain ⟨c',hc⟩ := frame_restrict (k := k) (by omega) h
  obtain ⟨C,hC⟩ := c'.schedule ((0,0,0) : Target k) hq
  exact ⟨C,fun A B => ⟨c'.output A B,(hC A B).symm,hc A B⟩⟩

end QuantumSwitch.Accuracy.Optimal.Moderate
