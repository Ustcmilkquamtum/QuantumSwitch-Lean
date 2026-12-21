import Accuracy.Optimal.Moments.Slot
import Accuracy.Lower.Frame.Euclidean

/-!
# Local input conditions for the moment argument

All norms in Bound are squared Euclidean norms. The batch operation
places the k pre-frame slices in one row. It uses one common memory and
one copy of the private instrument for all of them.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Slot

variable {k : ℕ} {X Y : Register} (S : Slot k X Y)

abbrev Hide := Release k × S.H

open scoped Classical in
def slice (i : Data k) : Matrix S.Hide X ℂ :=
  Matrix.of fun p x => if S.active p.2 then S.pre (p.1,p.2,i) x else 0

def batch (c : Bit) : Matrix S.Hide (Fin k × X) ℂ :=
  Matrix.of fun p a => S.slice (c,a.1) p a.2

def record (r : Release k) : Matrix S.Wire X ℂ :=
  Matrix.of fun p x => S.pre (r,p) x

/-- The visible outputs distinguish the two groups on the test. -/
def Incoherent : Prop :=
  ∀ (a b : Pair k) (x y : X),
    ∑ w : S.Wire, conj (S.pre (some (0,a),w) x) * S.pre (some (1,b),w) y = 0

/-- The record and all the memory are retained. These constraints refer
to one site, before any cumulative estimate. -/
structure Local (C z : ℝ) : Prop where
  fresh : ∀ c : Bit, Bound (C/k) (S.batch c)
  metric : Bound ((C*z/k)^2) ((S.batch 0)ᴴ * S.batch 1)
  test : S.Incoherent

variable {S} {C z : ℝ}

theorem Incoherent.zero (h : S.Incoherent) (a b : Pair k) :
    (S.record (some (0,a)))ᴴ * S.record (some (1,b)) = 0 := by
  ext x y
  exact h a b x y

theorem Incoherent.flip (h : S.Incoherent) (a b : Pair k) :
    (S.record (some (1,a)))ᴴ * S.record (some (0,b)) = 0 := by
  simpa using congrArg Matrix.conjTranspose (h.zero b a)

theorem Local.cross (h : S.Local C z) {c e : Bit} (hne : c ≠ e) :
    Bound ((C*z/k)^2) ((S.batch c)ᴴ * S.batch e) := by
  fin_cases c <;> fin_cases e
  · exact (hne rfl).elim
  · exact h.metric
  · simpa using h.metric.adjoint (sq_nonneg _)
  · exact (hne rfl).elim

variable (S)

def hit (i j : Data k) : Matrix S.Front X ℂ :=
  Matrix.of fun a x => if a.2.2 = i then S.slice j (a.1,a.2.1) x else 0

theorem hit_eq (i j : Data k) (r : Release k) (w : S.Wire) (x : X) :
    S.hit i j (r,w) x = (S.d i j * S.record r) w x := by
  classical
  rcases w with ⟨a,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · by_cases h : S.active a <;> by_cases hb : b = i <;>
      simp [hit,slice,d,record,h,hb,ite_mul]
  · intro c _ hc
    simp [d,Ne.symm hc]
  · simp

theorem pull_hit (i j : Data k) :
    S.preᴴ * S.hit i j = (S.slice i)ᴴ * S.slice j := by
  classical
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : S.active a <;> simp [hit,slice,ha,mul_ite]

theorem pull_hit_entry (c e : Bit) (i j : Fin k) (x y : X) :
    (S.preᴴ * S.hit (c,i) (e,j)) x y =
      ((S.batch c)ᴴ * S.batch e) (i,x) (j,y) := by
  rw [pull_hit]
  rfl

/-- Stack all k² changes of one orientation as a row of operators. -/
def hitRow (c e : Bit) : Matrix S.Front (Fin k × Fin k × X) ℂ :=
  Matrix.of fun y t => S.hit (c,t.1) (e,t.2.1) y t.2.2

def pullRow (c e : Bit) : Matrix X (Fin k × Fin k × X) ℂ :=
  S.preᴴ * S.hitRow c e

theorem hitRow_apply (c e : Bit) (u : Fin k × Fin k × X → ℂ)
    (p : S.Hide) (a : Bit) (i : Fin k) :
    (S.hitRow c e *ᵥ u) (p.1,p.2,a,i) =
      if a = c then (S.batch e *ᵥ (fun t => u (i,t))) p else 0 := by
  by_cases h : a = c
  · subst a
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,hitRow,hit,batch,
      ite_mul,Finset.sum_ite_irrel]
  · simp [Matrix.mulVec,dotProduct,hitRow,hit,h]

theorem hitRow_weight (c e : Bit) (u : Fin k × Fin k × X → ℂ) :
    weight (S.hitRow c e *ᵥ u) =
      ∑ i : Fin k, weight (S.batch e *ᵥ fun t => u (i,t)) := by
  simp only [weight, Fintype.sum_prod_type]
  simp_rw [show ∀ r h a i, (S.hitRow c e *ᵥ u) (r,h,a,i) =
      if a = c then (S.batch e *ᵥ fun t => u (i,t)) (r,h) else 0 from
        fun r h a i => S.hitRow_apply c e u (r,h) a i]
  simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {S}

theorem Local.row (h : S.Local C z) (c e : Bit) :
    Bound (C/k) (S.hitRow c e) := by
  intro u
  rw [S.hitRow_weight,weight_prod u,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h.fresh e _

end Slot
end QuantumSwitch.Accuracy.Optimal.Moments
