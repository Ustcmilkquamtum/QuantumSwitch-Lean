import Accuracy.Lower.Frame.Signal
import Accuracy.Lower.Frame.Rows

/-!
# Summing all matrix directions without a randomization argument

Bundle the matrix-unit label into a spectator. Its position depends
on whether the opening transfer is also storing the intermediate
block. These are just rearrangements of finite direct sums.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {k n : ℕ} {T X Y : Register} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {C : Comb T X Y n}

def expose (C : Comb T X Y n) (E R : Type) (l : Pair k) :
    (Space C E (Block k R) → ℂ) →ₗ[ℂ] (Space C E R → ℂ) where
  toFun v z := v ((l,z.1),z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exposeInner (C : Comb T X Y n) (E R : Type) (l : Pair k) :
    (Space C E (Block k (Block k R)) → ℂ) →ₗ[ℂ] (Space C E (Block k R) → ℂ) where
  toFun v z := v ((z.1.1,l,z.1.2),z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq R] in
theorem weight_expose (v : Space C E (Block k R) → ℂ) :
    weight v = ∑ l, weight (expose C E R l v) := by
  exact gather_weight (fun l => expose C E R l v)

omit [DecidableEq R] in
theorem weight_expose_inner (v : Space C E (Block k (Block k R)) → ℂ) :
    weight v = ∑ l, weight (exposeInner C E R l v) := by
  let f : Space C E (Block k (Block k R)) ≃ Space C E (Block k (Block k R)) :=
    { toFun := fun z => ((z.1.2.1,z.1.1,z.1.2.2),z.2)
      invFun := fun z => ((z.1.2.1,z.1.1,z.1.2.2),z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← weight_reindex f]
  exact gather_weight (fun l => exposeInner C E R l v)

theorem units_corner (k : ℕ) (R : Type) [DecidableEq R] (l : Pair k) (a r : R) :
    corner (units k R) (l,a) r = corner (withUnit R l) a r := by
  ext i j
  by_cases ha : a = r <;> simp [corner, units, withUnit, unitEntry, ha]

theorem collect_corner (k : ℕ) (R : Type) [DecidableEq R] (l : Pair k) (a r : R) :
    corner (collect k R) a (l,r) = (k : ℂ)⁻¹ • corner (withUnit R l) a r := by
  ext i j
  by_cases ha : a = r <;> simp [corner, collect, withUnit, unitEntry, ha, mul_ite]

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S] in
theorem keep_corner (D : Matrix (S × Fin k) (R × Fin k) ℂ) (l m : Pair k) (a : S) (r : R) :
    corner (keep D) (l,a) (m,r) = if l = m then corner D a r else 0 := by
  ext i j
  by_cases hl : l = m <;> simp [corner, keep, hl]

namespace Geometry

theorem expose_opening (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    (s : Fin n) (l : Pair k) (v : Space C (Private k) R → ℂ) :
    exposeInner C (Private k) R l (touch C s (G.opening c d mask (units k R)) v) =
      touch C s (G.opening c d mask (withUnit R l)) v := by
  funext ⟨⟨p,a⟩,h,y⟩
  change touch C s _ v ((p,l,a),h,y) = _
  simp only [touch_corners, opening_corner, units_corner]

theorem expose_closing (G : Geometry k) (c d : Bit)
    (D : Matrix (S × Fin k) (R × Fin k) ℂ)
    (t : Fin n) (l : Pair k) (v : Space C (Private k) (Block k (Block k R)) → ℂ) :
    expose C (Private k) S l (touch C t (G.closing c d (keep D)) v) =
      touch C t (G.closing c d D) (exposeInner C (Private k) R l v) := by
  funext ⟨a,h,y⟩
  change touch C t _ v ((l,a),h,y) = _
  rw [touch_corners, touch_corners, Fintype.sum_prod_type]
  conv => rhs; rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp [closing_corner, keep_corner, exposeInner]
  · intro m _ hm
    simp [closing_corner, keep_corner, Ne.symm hm]

theorem opening_collect (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    (s : Fin n) (v : Pair k → Space C (Private k) R → ℂ) :
    touch C s (G.opening c d mask (collect k R)) (gather v) =
      (k : ℂ)⁻¹ • ∑ l, touch C s (G.opening c d mask (withUnit R l)) (v l) := by
  funext ⟨⟨p,a⟩,h,y⟩
  rw [touch_corners, Fintype.sum_prod_type, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hm : p ∈ mask <;>
    simp [touch_corners, opening_corner, collect_corner, hm, gather, signal_smul,
      Finset.mul_sum, mul_assoc, mul_add]

end Geometry

namespace Location

variable {C : Comb (Wire k) X Y n}

theorem expose_first (B : Location k n) (c d : Bit) (mask : Finset (Pair k))
    (s : Fin n) (l : Pair k) (v : Space C (Private k) R → ℂ) :
    exposeInner C (Private k) R l (B.first c d mask (units k R) v s) =
      B.first c d mask (withUnit R l) v s :=
  B.G.expose_opening c d mask s l v

theorem expose_ordered (B A : Location k n) (c d : Bit) (mask : Finset (Pair k))
    (D : Matrix (S × Fin k) (R × Fin k) ℂ) (l : Pair k) (v : Space C (Private k) R → ℂ) :
    expose C (Private k) S l (B.ordered A c d mask (units k R) (keep D) v) =
      B.ordered A c d mask (withUnit R l) D v := by
  simp only [ordered, map_sum, Geometry.expose_closing, prior, expose_first]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
