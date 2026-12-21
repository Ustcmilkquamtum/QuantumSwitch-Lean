import Accuracy.Optimal.Precision.LocalBound

/-!
# Contracting the two private matrix-unit indices against a link
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared

def mixUnit (D : CMatrix (Pair k)) (l m : Pair k) := D (l.1,m.1) (l.2,m.2)

theorem mixUnit_sum (D : CMatrix (Pair k)) :
    (∑ l, ∑ m, mixUnit D l m • unit (l.1,m.1) (l.2,m.2)) = D := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [mixUnit,unit,Matrix.sum_apply,Matrix.single_apply,Fintype.sum_prod_type,
    ite_and,Finset.sum_ite_irrel]

namespace LocalBound

theorem mark_site {q : ℕ} (s : Fin q) (K : ℕ) (B : ℝ) {z : ℝ} (hz : 0 ≤ z)
    {D : CMatrix (Pair k)} (h : Bound (z^2) D) :
    Bound ((‖fee K B‖*z)^2) (markSite s K B D) := by
  refine at_site s (by positivity) ?_
  rw [aProbe,mul_pow]
  exact exposed ((moving 0 1 h (sq_nonneg _)).scalar _) (by positivity)

theorem link_bound [NeZero k] [NeZero K] {G : Geometry k} {O : Angles k K} {z : ℝ}
    (h : Prior.Allowed O z G) (b : Tag K) : Bound (z^2) (linkMetric G O b) :=
  place (O b.1).property.1 (O b.2).property.1 (sq_nonneg _) h.raw

end LocalBound

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (b : Tag K) (D : CMatrix (Pair k))

def letter :=
  attach C (S.campaign a) (leftTape C (S.campaign a) (markSite s K S.B D)) 1

theorem letter_sum :
    (∑ l, ∑ m, mixUnit D l m • S.atomA C a 0 1 s l m) = S.letter C a s D := by
  obtain ⟨L,hL⟩ := mark_linear s K S.B
  let P : CMatrix (Pair k) →ₗ[ℂ] CMatrix (S.Evidence C a) :=
    { toFun := fun U => attach C (S.campaign a) (leftTape C (S.campaign a) (L U)) 1
      map_add' := by
        intro X Y
        simp only [attach,leftTape,map_add,Matrix.add_kronecker,Matrix.kronecker_add]
      map_smul' := by
        intro z X
        simp only [attach,leftTape,map_smul,Matrix.smul_kronecker,Matrix.kronecker_smul,
          RingHom.id_apply] }
  have he := congrArg P (mixUnit_sum D)
  simp only [map_sum,map_smul] at he
  simp only [P,LinearMap.coe_mk,AddHom.coe_mk,hL] at he
  exact he

theorem letter_mark :
    (S.law C a F).filtration.Mark (atA s) (S.letter C a s D) := by
  rw [← letter_sum]
  exact Filtration.Mark.sum _ fun l _ => Filtration.Mark.sum _ fun m _ =>
    (S.mark_left C a F 0 1 s l m 1 (by decide)).scale _

theorem letter_bound {z : ℝ} (hz : 0 ≤ z) (h : Bound (z^2) D) :
    Bound ((‖fee K S.B‖*z)^2) (S.letter C a s D) :=
  ((LocalBound.mark_site s K S.B hz h).tensor_right.tensor_right).tensor_left

def linked (t : Fin q) (v : S.Evidence C a → ℂ) :=
  ∑ s ∈ Finset.Iic t, S.letter C a s (linkMetric S.G S.O b) *ᵥ v

theorem linked_eq (t : Fin q) (v : S.Evidence C a → ℂ) :
    (∑ l, ∑ m, mixUnit (linkMetric S.G S.O b) l m •
       S.aFree C a 0 1 l m (Finset.Iic t) v) = S.linked C a b t v := by
  simp only [aFree,Finset.smul_sum,linked,← letter_sum,Matrix.sum_mulVec,Matrix.smul_mulVec]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem linked_weight (t : Fin q) (p : Trial K) {z : ℝ} (hz : 0 ≤ z)
    (h : Prior.Allowed S.O z S.G) :
    weight (S.linked C a b t (S.state C a F p)) ≤
      q * (‖fee K S.B‖ * z)^2 := by
  have hv := S.state_initial C a F p
  rw [linked,Filtration.Last.sum_weight _ atA atA_inj (fun i _ =>
    (S.letter_mark C a F i _).new (hv.mono (Nat.zero_le _)))]
  refine (Finset.sum_le_sum (s := Finset.Iic t)
    (fun i _ => S.letter_bound C a i _ hz (LocalBound.link_bound h b) (S.state C a F p))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,S.state_mass,mul_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
    (Finset.card_le_univ (Finset.Iic t)).trans_eq (Fintype.card_fin _)) (sq_nonneg _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
