import Accuracy.Optimal.Precision.PlanInsert

/-!
# Derivatives and compensated derivatives as sums of local insertions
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

open Moments Transcript World

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)
  [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (p : Trial K)


variable (c e : Bit) (l : Pair k) (w : World k K)

theorem sweep_split (r : Label K) :
    sweep C r G O F c e l =
      (∑ s, atCall C (fills G O F) (timeA s) (dA r G O F c e l)) +
      ∑ s, atCall C (fills G O F) (timeB s) (dB r F c e l) := by
  change (∑ t : Fin (2*q), atCall C (fills G O F) t (change r G O F c e l t.val)) = _
  rw [← Equiv.sum_comp (weave q),Fintype.sum_sum_type]
  simp [weave,timeA,timeB,World.change]

theorem pulse_only (r : Label K) (ha : r ≠ World.A K) (ht : ∀ a, r ≠ T a) :
    ((P.capture d C).wave G O p).pulse r c e l w =
       ∑ s, L.insertB G O (frames w) s (dB r (frames w) c e l) *ᵥ
         ((P.capture d C).wave G O p).field w := by
  change (P.capture d C).emit p (sweep C r G O (frames w) c e l) = _
  rw [sweep_split,local_else _ _ _ _ _ _ _ ha ht]
  simp only [map_zero,Finset.sum_const_zero,zero_add,map_sum,L.at_B]
  rfl

theorem corrected_eq :
    ((P.capture d C).wave G O p).corrected c e G O l w =
      (∑ s, L.insertA G O (frames w) s (fixedA G O (frames w) c e l) *ᵥ
        ((P.capture d C).wave G O p).field w) +
      ∑ s, L.insertB G O (frames w) s (fixedB G O (frames w) c e l) *ᵥ
        ((P.capture d C).wave G O p).field w := by
  have hc (r : Label K) (u : Pair k) :
      ((P.capture d C).wave G O p).pulse r c e u w =
        (P.capture d C).emit p (sweep C r G O (frames w) c e u) := rfl
  simp only [Wave.corrected,ContinuousMap.add_apply,ContinuousMap.sum_apply,
      ContinuousMap.smul_apply,hc,sweep_split,← map_smul,← map_sum,← map_add]
  simp only [smul_add,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  simp only [Finset.smul_sum]
  have process (t : Fin q → Fin (2*q)) (Z : Label K → Pair k → Box k K) :
      (∑ s, atCall C (fills G O (frames w)) (t s) (Z (A K) l)) +
        (∑ a, ∑ r : Pair k, ∑ s, energy G O c e l a r.1 r.2 •
           atCall C (fills G O (frames w)) (t s) (Z (T a) r)) =
      ∑ s, atCall C (fills G O (frames w)) (t s)
        (Z (A K) l + ∑ a, ∑ r : Pair k, energy G O c e l a r.1 r.2 • Z (T a) r) := by
    simp only [map_add,map_sum,map_smul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm (f := fun s a => ∑ r : Pair k, energy G O c e l a r.1 r.2 •
      atCall C (fills G O (frames w)) (t s) (Z (T a) r))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [process timeA (fun a r => dA a G O (frames w) c e r),
    process timeB (fun a r => dB a (frames w) c e r)]
  rw [map_add,map_sum,map_sum]
  simp only [L.at_A,L.at_B]
  rfl

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
