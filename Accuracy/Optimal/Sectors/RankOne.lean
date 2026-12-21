import Accuracy.Optimal.Moments.Gain
import Accuracy.Optimal.Shared.RowTail

/-! # A rank-one change in an arbitrary direction of the full frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Gaussian

def tilt (w : Data k → ℂ) : CMatrix (Data k) := 1 + ray w

theorem tilt_gram {w : Data k → ℂ} (hw : weight w = 1) :
    (tilt w)ᴴ * tilt w = 1 + (3:ℝ) • ray w := by
  have hh : lengthSq w = 1 := hw
  rw [tilt,Matrix.conjTranspose_add,Matrix.conjTranspose_one,ray_adjoint,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,ray_square,hh,one_smul]
  rw [show (3:ℝ) = 1+1+1 by norm_num,add_smul,add_smul,one_smul]
  abel

theorem tilt_boost {w : Data k → ℂ} (hw : weight w = 1) :
    (tilt w)ᴴ * tilt w = boost w (Real.log 4) := by
  rw [tilt_gram hw,boost,Real.exp_log (by norm_num)]
  norm_num

variable (S : Slot k X Y) (w : Data k → ℂ)

def singleRow : Matrix S.Hide X ℂ := ∑ i, conj (w i) • S.slice i

theorem pull_ray : S.pull (ray w) = (singleRow S w)ᴴ * singleRow S w := by
  simp only [Slot.pull_def,Slot.pull_hit,ray,Matrix.vecMulVec_apply,Pi.star_apply,
    singleRow,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,starRingEnd_apply,
    star_star,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

def feed (c : Bit) (v : X → ℂ) (p : Fin k × X) := conj (w (c,p.1)) * v p.2

theorem feed_bound (hw : weight w = 1) (c : Bit) (v : X → ℂ) :
    weight (feed w c v) ≤ weight v := by
  have hh : weight (fun i => w (c,i)) ≤ 1 := by
    rw [← hw,weight_prod w]
    exact Finset.single_le_sum (f := fun b => weight fun i => w (b,i))
      (fun b _ => weight_nonneg _) (Finset.mem_univ c)
  simp only [feed,weight,Fintype.sum_prod_type,norm_mul,Complex.norm_conj,mul_pow,
    ← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_of_le_one_left (weight_nonneg v) hh

theorem row_feed (v : X → ℂ) :
    singleRow S w *ᵥ v = ∑ c, S.batch c *ᵥ feed w c v := by
  rw [singleRow,Fintype.sum_prod_type,Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  funext y
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Fintype.sum_prod_type,Slot.batch,Matrix.of_apply,feed,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

variable {S w}

theorem fresh_ray (h : S.Local A z) (ha : 0 ≤ A) (hw : weight w = 1) :
    S.Gain (4*(A/k)) (ray w) := by
  intro v
  have he (c : Bit) := (h.fresh c (feed w c v)).trans
    (mul_le_mul_of_nonneg_left (feed_bound w hw c v) (by positivity))
  rw [pull_ray,energy,← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
    overlap_self,Complex.ofReal_re,row_feed,Fin.sum_univ_two]
  exact (weight_add_le _ _).trans (by linarith only [he 0,he 1])

theorem slot_rank_one (h : S.Local A z) (ha : 0 ≤ A) (hi : S.Isometric)
    (hw : weight w = 1) (V : Basis k) :
    Bound (1+12*(A/k)) (S.plug (V.val*tilt w)) := by
  have hp := (fresh_ray h ha hw).scale (by norm_num : (0:ℝ) ≤ 3)
  rw [show 3*(4*(A/(k:ℝ))) = 12*(A/k) by ring] at hp
  exact hp.plug hi V _ (tilt_gram hw)

end QuantumSwitch.Accuracy.Optimal.Sectors
