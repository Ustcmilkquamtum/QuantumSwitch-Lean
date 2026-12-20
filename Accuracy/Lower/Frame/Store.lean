import Accuracy.Lower.Frame.Seed
import Accuracy.Lower.Frame.MotionStart

/-!
# The x-independent seed of the combined replacement

The factorization uses only the block-register algebra and the row
norm. The weight of the seed already sums over all incoming y.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped Kronecker

variable {k n : ℕ} {X Y : Register} {C : Comb (Wire k) X Y n}
  {b : Base (Wire k) (Private k) n} {R : Type} [DecidableEq R] [Fintype R]
  {B : Location k n} {c d : Bit} {P : CMatrix (Pair k)} {v : Space C (Private k) R → ℂ}

namespace Geometry

theorem seed_write (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    {p : Pair k} (hp : p ∈ mask) (w : Block k R × Private k → ℂ) (r : R) (e : Private k) :
    (G.opening c d mask (collect k R) *ᵥ w) ((p,r),e) =
      (G.writeX c p.1 *ᵥ fun i => (G.seedMap d R *ᵥ w) ((p.2,r),i)) e := by
  let z := ((1 : CMatrix (Block k R)) ⊗ₖ G.decode d) *ᵥ w
  let u : Fin k → ℂ := fun i => (collect k R *ᵥ fixedX z p.2) (r,i)
  have he : (fun i => (G.seedMap d R *ᵥ w) ((p.2,r),i)) = store k *ᵥ u := by
    funext i
    rw [seedMap, ← Matrix.mulVec_mulVec, seed_raw_apply]
  have he' : (fun q => (openRaw mask (collect k R) *ᵥ z) ((p,r),q)) = plug p.1 *ᵥ u := by
    funext ⟨x,i⟩
    rw [open_apply, plug_apply]
    simp only [hp, true_and]
    rfl
  rw [he, writeX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u,
    store_iso, Matrix.one_mulVec, opening, directed, ← Matrix.mulVec_mulVec, tensor_vector,
    ← Matrix.mulVec_mulVec, ← he']

theorem seed_touch (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    {p : Pair k} (hp : p ∈ mask) (s : Fin n)
    (w : Space C (Private k) (Block k R) → ℂ) :
    expose C (Private k) R p (touch C s (G.opening c d mask (collect k R)) w) =
      recordOp C R s (G.writeX c p.1) (grab C (Private k) R p.2 (touch C s (G.seedMap d R) w)) := by
  funext a
  obtain ⟨⟨o,r,e⟩,rfl⟩ := (splitAt C s (Private k) R).surjective a
  change atRecord s (touch C s (G.opening c d mask (collect k R)) w) o ((p,r),e) =
    atRecord s (touch C s ((1 : CMatrix R) ⊗ₖ G.writeX c p.1)
      (grab C (Private k) R p.2 (touch C s (G.seedMap d R) w))) o (r,e)
  rw [touch_record, touch_record, tensor_vector, seed_write G c d mask hp]
  simp only [← touch_record]
  rfl

end Geometry

namespace Motion

variable (m : Motion b B c d P v)

def seed (s : Fin n) : Space C (Private k) (Fin k × R) → ℂ :=
  touch C s (B.G.seedMap d R) (gather (m.resp s))

theorem seed_weight [NeZero k] (hp : Bound 1 P) {s : Fin n} (hs : s ∈ B.slots) :
    weight (m.seed s) ≤ 4 * weight v := by
  have he := touch_bound (B.G.seed_bound d R) s (gather (m.resp s))
  refine he.trans ((mul_le_mul_of_nonneg_left (m.gather_bound hp hs)
    (by positivity : 0 ≤ (k : ℝ)⁻¹ * 4)).trans (le_of_eq ?_))
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

theorem seed_history (hB : B.Fits b) (hz : B.G.face c d * P = 0)
    {s t : Fin n} (hs : s ∈ B.slots) (hst : s < t) (y : Fin k) :
    grab C (Private k) R y (m.seed s) ∈ sector C R (b.before t.val) :=
  grab_mem y (Base.touch_before hst _ (Base.earlier (m.gather_last hB hz s hs) hst))

theorem same_store (mask : Finset (Pair k)) {p : Pair k} (hp : p ∈ mask) (s : Fin n) :
    expose C (Private k) R p (m.same mask s) =
      recordOp C R s (B.G.writeX c p.1) (grab C (Private k) R p.2 (m.seed s)) :=
  B.G.seed_touch c d mask hp s _

theorem same_entry (mask : Finset (Pair k)) {p : Pair k} (hp : p ∈ mask) (s : Fin n) :
    expose C (Private k) R p (m.same mask s) =
      (k : ℂ)⁻¹ • ∑ l, recordOp C R s (B.G.signal c d p (unitEntry l)) (m.resp s l) := by
  simp only [same, Geometry.opening_collect, map_smul, map_sum, opening_unit, ite_eq_left hp]

theorem same_zero (mask : Finset (Pair k)) {p : Pair k} (hp : p ∉ mask) (s : Fin n) :
    expose C (Private k) R p (m.same mask s) = 0 := by
  simp only [same, Geometry.opening_collect, map_smul, map_sum, opening_unit, ite_eq_right hp,
    Finset.sum_const_zero, smul_zero]

end Motion
end QuantumSwitch.Accuracy.Lower.Frame
