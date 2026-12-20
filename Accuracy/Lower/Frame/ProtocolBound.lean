import Accuracy.Lower.Frame.Aggregate
import Paper.Exact.Dimension

/-!
# The private metric bound for a purified simulation

Use the same comb for every choice of both metrics and both frames.
Changing a private metric does not change the averaged raw array.
Only the two diagrams evaluated on this array vary.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {k n d M N : ℕ} [NeZero k] {ε : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {K : ℝ}

def firstSlots (n : ℕ) := Finset.univ.filter fun j : Fin n => j.val % 2 = 0
def lastSlots (n : ℕ) := Finset.univ.filter fun j : Fin n => j.val % 2 ≠ 0

theorem slots_disjoint (n : ℕ) : Disjoint (firstSlots n) (lastSlots n) := by
  exact Finset.disjoint_left.mpr fun j hj ht =>
    (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hj).2

theorem slots_cover (n : ℕ) : firstSlots n ∪ lastSlots n = Finset.univ := by
  ext i
  simp [firstSlots,lastSlots]
  omega

def placed (S : Finset (Fin n)) (G : Geometry k) : Location k n := ⟨G,1,S⟩

def AlternatingSimulation (C : Protocol k n) (ε : ℝ) : Prop :=
  ∀ A B : Channel (Target k) (Target k), ∃ Φ : Channel (Visible k) (Visible k),
    Φ.map = C.run (fun j => (Comb.alternating A B j).map) ∧ CompleteBound Φ (qSwitch A B) ε

theorem AlternatingSimulation.pair {C : Protocol k n} (h : AlternatingSimulation C ε)
    (A B : Geometry k) (U V : Basis k) :
    Location.SimulatesPair C ((placed (firstSlots n) A).frame U)
      ((placed (lastSlots n) B).frame V) ε := by
  obtain ⟨Φ,hΦ,he⟩ := h (A.channel U) (B.channel V)
  refine ⟨Φ,?_,he⟩
  rw [hΦ,← physical_map]
  congr 1
  funext j
  by_cases hj : j.val % 2 = 0
  · have hn : j ∉ ((placed (lastSlots n) B).frame V).slots := by
      simp [placed,Location.frame,lastSlots,hj]
    rw [Comb.alternating,ite_eq_left hj, Location.family,ite_eq_right hn]
    rfl
  · have hn : j ∈ ((placed (lastSlots n) B).frame V).slots := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [Comb.alternating,ite_eq_right hj,Location.family,ite_eq_left hn]
    rfl

set_option maxHeartbeats 600000 in
theorem AlternatingSimulation.lower {C : Protocol k n} (h : AlternatingSimulation C ε)
    (hk : k^2 ≤ n) (hε : 0 ≤ ε) (hK : 0 ≤ K) (l : Law k μ K) :
    baseline k l.I ≤ 3072 * errorScale n k ε + 16 * K * k^2 * ε := by
  let A := placed (firstSlots n) (Geometry.flat k)
  let B := placed (lastSlots n) (Geometry.flat k)
  refine l.squeeze (Location.diagram C A B) (Location.meanArray C A B) hε hK ?_ ?_
  · intro z hx hy
    obtain ⟨X,hX⟩ := l.realise _ hx
    obtain ⟨Y,hY⟩ := l.realise _ hy
    have ht := Location.average_bound (A := placed (firstSlots n) X)
      (B := placed (lastSlots n) Y) hk (slots_disjoint n) (slots_cover n) l.symm
      (l.norm _ hx) (l.norm _ hy) (hX.symm ▸ l.horizontal _ hx)
      (hY.symm ▸ l.horizontal _ hy) (h.pair X Y)
    rw [← Location.mean_response C (slots_disjoint n) (slots_cover n)] at ht
    rw [Law.response,← hX,← hY]
    exact ht
  · intro z hx hy
    obtain ⟨X,hX⟩ := l.realise _ hx
    obtain ⟨Y,hY⟩ := l.realise _ hy
    have ht := Location.mean_error (A := placed (firstSlots n) X)
      (B := placed (lastSlots n) Y) (slots_disjoint n) (slots_cover n)
      (l.cost_positive z) (l.cost_bound z) (h.pair X Y)
    rw [Law.measured,Law.measured,← hX,← hY]
    exact ht

theorem frame_restrict (hk : 6*k ≤ d) {c : SwitchCircuit (.dim d) M N} (h : c.Simulates ε) :
    ∃ c' : SwitchCircuit (Wire k) M N, c'.Simulates ε := by
  have hc : Fintype.card (Target k) ≤ Fintype.card (Fin d) := by
    simp [Target,Data,Bit]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨_, Paper.Exact.restrictTarget_simulates (a := Wire k) (b := .dim d)
    (ReferenceIsometry.ofInjective e e.injective)
    (QIT.Classical.basisState ((0,0,0) : Target k)) h⟩

theorem protocol_lower {c : SwitchCircuit (.dim d) M N} (h : c.Simulates ε)
    (hk : 6*k ≤ d) (hε : 0 ≤ ε) (hK : 0 ≤ K) (l : Law k μ K) :
    baseline k l.I ≤ 3072 * errorScale (2 * max (M+N) (k^2)) k ε + 16 * K * k^2 * ε := by
  obtain ⟨c',hc⟩ := frame_restrict hk h
  obtain ⟨C,hC⟩ := c'.schedule ((0,0,0) : Target k) (le_max_left (M+N) (k^2))
  have hsim : AlternatingSimulation C ε :=
    fun A B => ⟨c'.output A B,(hC A B).symm,hc A B⟩
  exact hsim.lower (by omega) hε hK l

end QuantumSwitch.Accuracy.Lower.Frame
