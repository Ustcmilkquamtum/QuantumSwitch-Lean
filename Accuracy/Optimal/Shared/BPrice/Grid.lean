import Accuracy.Optimal.Shared.BPrice.Fee

/-! # The two-coordinate Bell form and the unscaled transfer -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

def grid {X : Type} [Fintype X] (G : Pair k → Pair k → CMatrix X)
    (f : Pair k → X → ℂ) : ℝ :=
  ∑ p, ∑ r, (overlap (f p) (G p r *ᵥ f r)).re

theorem grid_gram {X Y : Type} [Fintype X] [Fintype Y]
    (M : Pair k → Matrix Y X ℂ) {G : Pair k → Pair k → CMatrix X}
    (h : ∀ p r, (M p)ᴴ * M r = G p r) (f : Pair k → X → ℂ) :
    grid G f = weight (∑ p, M p *ᵥ f p) := by
  simp only [grid,weight_many _ M f,h]

theorem joint_sum {X : Type} [AddCommMonoid X] (f : Pair k → Pair k → X) :
    (∑ l, ∑ m, f l m) =
      ∑ u : Pair k, ∑ p : Pair k, f (u.1,p.1) (u.2,p.2) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def tab (p r : Pair k) : CMatrix (S.Evidence C a) :=
  S.piece C a false s e e (columnUnit (p.1,r.1)) (columnUnit (p.2,r.2)) 1

def unit (u p : Pair k) :=
  S.piece C a false s c e (columnUnit (u.1,p.1)) (columnUnit (u.2,p.2)) 1

theorem unit_cross (u v p r : Pair k) :
    (unit S C a c e s u p)ᴴ * unit S C a c e s v r =
      if u = v then tab S C a e s p r else 0 := by
  simp only [unit,Setting.piece_adj,Setting.piece_mul,Matrix.conjTranspose_one,
    Matrix.one_mul,col_adj,col_mul,tab,Prod.ext_iff]
  split_ifs <;> try simp [Setting.piece_zero₁,Setting.piece_zero₂]
  all_goals grind

variable (v : Pair k → Pair k → S.Evidence C a → ℂ)

def row (u : Pair k) := ∑ p : Pair k,
  unit S C a c e s u p *ᵥ v (u.1,p.1) (u.2,p.2)

theorem row_weight (u : Pair k) :
    weight (row S C a c e s v u) =
      grid (tab S C a e s) (fun p => v (u.1,p.1) (u.2,p.2)) := by
  apply Eq.symm
  exact grid_gram (unit S C a c e s u) (by simp [unit_cross]) _

theorem row_orthogonal (u : Pair k) (_ : u ∈ Finset.univ)
    (w : Pair k) (_ : w ∈ Finset.univ) (h : u ≠ w) :
    overlap (row S C a c e s v u) (row S C a c e s v w) = 0 := by
  simp only [row,overlap_sum_left,overlap_sum_right,overlap_apply,Matrix.mulVec_mulVec,
    unit_cross,ite_eq_right h,Matrix.zero_mulVec,overlap_zero_right,Finset.sum_const_zero]

theorem row_charge :
    weight (∑ l, ∑ m, S.atomB C a c e s l m *ᵥ v l m) ≤
      144 * ∑ u : Pair k, grid (tab S C a e s) (fun p => v (u.1,p.1) (u.2,p.2)) := by
  simp only [Setting.atomB,marked,← Matrix.mulVec_mulVec,← Matrix.mulVec_sum]
  refine (price_bound S C a s _).trans_eq ?_
  rw [joint_sum]
  change _ * weight (∑ u, row S C a c e s v u) = _
  rw [weight_sum _ _ (row_orthogonal S C a c e s v)]
  simp only [row_weight]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
