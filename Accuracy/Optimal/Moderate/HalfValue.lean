import Accuracy.Optimal.Moderate.JointFrames

/-! # A pointwise bound for an oriented half of the closed signal -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}


open Thresholds
variable {R : Thresholds k} {b : Bit}

def layout (A B : Location k n) (t : Fin n) := if t ∈ B.slots then B.G else A.G

omit [NeZero k] in
theorem layout_swap (hd : Disjoint A.slots B.slots) (hf : A.slots ∪ B.slots = Finset.univ) :
    layout A B = layout B A := by
  funext t
  have h := Finset.mem_union.mp (hf.symm ▸ Finset.mem_univ t : t ∈ A.slots ∪ B.slots)
  rcases h with h | h
  · simp [layout,h,Finset.disjoint_left.mp hd h]
  · simp [layout,h,Finset.disjoint_left.mp hd.symm h]

def halfValue (C : Protocol k n) (p : ℝ) (A B : Location k n) (b d : Bit) :=
  cycle A.slots B.slots (layout A B) (readActive C p A B b 0) (readActive C p B A d 0)

theorem half_continuous {Z : Type} [TopologicalSpace Z] {U V : Z → Basis k}
    (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (hU : Continuous U) (hV : Continuous V) (b d : Bit) :
    Continuous (fun z => halfValue C p (A.frame (U z)) (B.frame (V z)) b d) :=
  joint_cycle A.slots B.slots (layout A B) (joint_active C p A B hU hV b 0)
    (joint_active C p B A hV hU d 0)

def closedValue (C : Protocol k n) (p : ℝ) (A B : Location k n) :=
  closed A.slots B.slots (layout A B) (stripped C p A B 0 0) (stripped C p A B 1 0)

theorem halves_eq (C : Protocol k n) (p : ℝ) (hd : Disjoint A.slots B.slots)
    (hf : A.slots ∪ B.slots = Finset.univ) :
    (closedValue C p A B).re = (halfValue C p A B 0 1).re + (halfValue C p B A 1 0).re := by
  have he : stripped C p A B 1 0 = readActive C p B A 1 0 := by
    rw [stripped,readActive,full,full,fills_swap p hd hf]
    rfl
  rw [closedValue,he,closed_order hd,halfValue,halfValue,layout_swap hd hf]
  rfl

namespace Limits

variable (H : Limits R n p)

def halfPrice (ε a : ℝ) := 16 * (H.backwards ε + a^2 * H.whole)

theorem half_order {d : Bit} (hc : GoodOrder C p ε A B b) (hc' : GoodOrder C p ε B A d)
    (hf : A.slots ∪ B.slots = Finset.univ) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (halfValue C p A B b d).re + 512 * debit k * (H.work C A B b).re ≤
      H.halfPrice ε a := by
  have hh := H.all_pairs hc' (fun s t => reversed A.slots B.slots t s)
    (fun _ _ h => h.2.2.ne)
  have he : (H.setup B A).D = (H.setup A B).D := (layout_swap hc.disjoint hf).symm
  rw [he] at hh
  have hb := cycle_bound (R.instrument n) A.slots B.slots (H.setup A B).D
    (readActive C p A B b 0) (readActive C p B A d 0) ha
  have hu := mul_le_mul_of_nonneg_left hh (sq_nonneg a)
  change 2 * a * (cycle A.slots B.slots (H.setup A B).D
    (readActive C p A B b 0) (readActive C p B A d 0)).re + _ ≤ _
  unfold halfPrice
  linarith only [hb,hu,H.reverse_estimate hc]

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
