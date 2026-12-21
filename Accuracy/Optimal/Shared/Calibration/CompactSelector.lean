import Accuracy.Optimal.Shared.Calibration.Cuts

/-!
# A measurable choice for a closed relation with compact target

For each radius use the first point of a dense sequence close to a
witness. At the next radius require the two chosen points to be close.
The geometric bound gives a measurable limit in the required closed set.
-/

open Matrix QIT MeasureTheory TopologicalSpace Filter
open scoped Topology Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower Lower.Frame

namespace Selection

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (R : X → Y → Prop) (hR : IsClosed {p : X × Y | R p.1 p.2})

def near (x : X) (y : Y) (r : ℝ) : Prop := ∃ z, R x z ∧ dist y z ≤ r

include hR

omit [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [Nonempty Y] in
theorem near_closed (y : Y) (r : ℝ) : IsClosed {x | near R x y r} := by
  have hh := isClosedMap_fst_of_compactSpace _
    (hR.inter (isClosed_le (continuous_const.dist continuous_snd) continuous_const
      (f := fun p : X × Y => dist y p.2) (g := fun _ => r)))
  convert hh using 1
  ext x
  simp [near]

omit [BorelSpace Y] in
theorem choose_near {r : ℝ} (hr : 0 < r) (P : X → Y → Prop)
    (hp : ∀ y, MeasurableSet {x | P x y})
    (he : ∀ x, ∃ z, R x z ∧ ∀ y, dist y z ≤ r → P x y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, near R x (f x) r ∧ P x (f x) := by
  classical
  let s := denseSeq Y
  let test (x : X) (i : ℕ) := near R x (s i) r ∧ P x (s i)
  have hx (x : X) : ∃ i, test x i := by
    obtain ⟨z,hz,hp'⟩ := he x
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Y) z r hr
    have ht : dist (s i) z ≤ r := by rw [dist_comm]; exact hi.le
    exact ⟨i,⟨z,hz,ht⟩,hp' (s i) ht⟩
  have hs (i : ℕ) : MeasurableSet {x | test x i} :=
    (near_closed R hR (s i) r).measurableSet.inter (hp (s i))
  exact ⟨fun x => s (Nat.find (hx x)),(measurable_of_countable s).comp
    (measurable_find hx hs),fun x => Nat.find_spec (hx x)⟩

theorem select (h : ∀ x, ∃ y, R x y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, R x (f x) := by
  classical
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  let B (n : ℕ) := {f : X → Y // Measurable f ∧ ∀ x, near R x (f x) (r n)}
  obtain ⟨f₀,h₀,hf₀⟩ := choose_near R hR (hr 0) (fun _ _ => True)
    (fun _ => by simp) (fun x => by obtain ⟨y,hy⟩ := h x; exact ⟨y,hy,fun _ _ => trivial⟩)
  let start : B 0 := ⟨f₀,h₀,fun x => (hf₀ x).1⟩
  have step (n : ℕ) (f : B n) :
      ∃ g : B (n+1), ∀ x, dist (f.val x) (g.val x) ≤ 2*r n := by
    obtain ⟨g,hg,hg'⟩ := choose_near R hR (hr (n+1))
      (fun x y => dist (f.val x) y ≤ 2*r n)
      (fun _ => measurableSet_le (f.property.1.dist measurable_const) measurable_const)
      (fun x => by
        obtain ⟨z,hz,hd⟩ := f.property.2 x
        refine ⟨z,hz,fun y hy => (dist_triangle_right _ _ z).trans ?_⟩
        have he : r (n+1) = r n * (1/2) := pow_succ _ _
        linarith [hr n])
    exact ⟨⟨g,hg,fun x => (hg' x).1⟩,fun x => (hg' x).2⟩
  choose advance hd using step
  let f : ∀ n, B n := Nat.rec start advance
  have ht (x : X) : ∃ y, Tendsto (fun n => (f n).val x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
      (fun n => hd n (f n) x))
  choose g hg using ht
  refine ⟨g,measurable_of_tendsto_metrizable (f:=fun n => (f n).val)
    (fun n => (f n).property.1) (tendsto_pi_nhds.mpr hg),?_⟩
  intro x
  have hz (n) : ∃ z, R x z ∧ dist ((f n).val x) z ≤ r n := (f n).property.2 x
  choose z h₁ h₂ using hz
  have hl : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₃ : Tendsto z atTop (𝓝 (g x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hl.add (tendsto_iff_dist_tendsto_zero.mp (hg x)))
    exact (dist_triangle (z n) ((f n).val x) (g x)).trans
      (add_le_add (by rw [dist_comm]; exact h₂ n) le_rfl)
  exact (hR.preimage (continuous_const.prodMk continuous_id : Continuous
    (fun y => (x,y)))).mem_of_tendsto h₃ (Eventually.of_forall h₁)

/-- Choose on the closed set of points that admit a witness. The map
is defined and measurable on all of the ambient parameter space. -/
theorem select_some :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (∃ y, R x y) → R x (f x) := by
  classical
  let D := {x | ∃ y, R x y}
  have hD : IsClosed D := by
    convert isClosedMap_fst_of_compactSpace _ hR using 1
    ext x
    simp [D]
  have hS : IsClosed {p : D × Y | R p.1.val p.2} :=
    hR.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨f,hf,hg⟩ := select (fun x : D => R x.val) hS (fun x => x.property)
  let g (_ : (Dᶜ : Set X)) := Classical.arbitrary Y
  refine ⟨_,Measurable.dite hf (g:=g) measurable_const hD.measurableSet,?_⟩
  intro x hx
  rw [dite_eq_left (show x ∈ D from hx)]
  exact hg ⟨x,hx⟩

end Selection

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
