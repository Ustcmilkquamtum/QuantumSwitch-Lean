import Accuracy.Optimal.Precision.FullMarks

/-!
# Time-indexed sums for a single realized circuit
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (v : S.Evidence C a → ℂ) (p : Trial K) (w : World k K)

def differences (m : Pair k) (r : Fin q) :=
  S.deltaFirst C a F c e r m + S.deltaLast C a F c e r m

abbrev packet := (S.capture C a).wave S.G S.O p

theorem pulseU :
    (S.packet C a p).pulse (U K) c e l w =
      ∑ r, S.deltaU C a (frames w) c e r l *ᵥ S.state C a (frames w) p :=
  (S.staged C a).pulse_only S.G S.O p c e l w _ (by simp [U,A]) (by simp [U,T])

theorem pulseB :
    (S.packet C a p).pulse (World.B K) c e l w =
      ∑ r, S.deltaB C a (frames w) c e r l *ᵥ S.state C a (frames w) p :=
  (S.staged C a).pulse_only S.G S.O p c e l w _ (by norm_num [World.B,A]) (fun _ => by simp [World.B,T])

theorem pulse_corrected :
    (S.packet C a p).corrected c e S.G S.O m w =
      ∑ r, S.differences C a (frames w) c e m r *ᵥ S.state C a (frames w) p := by
  simp only [differences,Matrix.add_mulVec,Finset.sum_add_distrib]
  exact (S.staged C a).corrected_eq S.G S.O p c e m w

def pathU :=
  (k:ℂ)⁻¹ • ∑ t, ∑ s, ∑ l,
    S.rowA C a c e s l *ᵥ (S.deltaU C a F c e t l *ᵥ v)

def pathB :=
  ((k:ℂ)⁻¹)^2 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, ∑ m,
    S.orderTerm C a c e s l m t *ᵥ (∑ r, S.deltaB C a F c e r m *ᵥ v)

def pathA :=
  ((k:ℂ)⁻¹)^2 • ∑ t, ∑ s ∈ Finset.Iic t, ∑ l, ∑ m,
    S.reverseTerm C a c e s l m t *ᵥ (∑ r, S.differences C a F c e m r *ᵥ v)

theorem liftU :
    (S.packet C a p).lift c e (S.paid C a c e).single (U K) w =
      S.pathU C a (frames w) c e (S.state C a (frames w) p) := by
  simp only [Wave.lift,ContinuousMap.sum_apply,latent_apply,pulseU]
  change (∑ l, S.full C a ((S.paid C a c e).single l) *ᵥ _) = _
  simp only [full_single,Matrix.smul_mulVec,Matrix.sum_mulVec,← Finset.smul_sum,pathU]
  simp only [Matrix.mulVec_sum]
  congr 1
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

theorem liftB :
    (S.packet C a p).lift c e (S.paid C a c e).ordered (World.B K) w =
      S.pathB C a (frames w) c e (S.state C a (frames w) p) := by
  simp only [Wave.lift,ContinuousMap.sum_apply,latent_apply,pulseB]
  change (∑ m, S.full C a ((S.paid C a c e).ordered m) *ᵥ _) = _
  simp only [full_ordered,Matrix.smul_mulVec,Matrix.sum_mulVec,← Finset.smul_sum,pathB]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem path_ab :
    (S.packet C a p).ab c e (S.paid C a c e).single (S.paid C a c e).ordered w =
      S.pathU C a (frames w) c e (S.state C a (frames w) p) -
      S.pathB C a (frames w) c e (S.state C a (frames w) p) := by
  rw [Wave.ab,ContinuousMap.sub_apply,liftU,liftB]

theorem path_ba :
    (S.packet C a p).ba c e S.G S.O (S.paid C a c e).reverse w =
      S.pathA C a (frames w) c e (S.state C a (frames w) p) := by
  simp only [Wave.ba,ContinuousMap.sum_apply,latent_apply,pulse_corrected]
  change (∑ m, S.full C a ((S.paid C a c e).reverse m) *ᵥ _) = _
  simp only [full_reverse,Matrix.smul_mulVec,Matrix.sum_mulVec,← Finset.smul_sum,pathA]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
