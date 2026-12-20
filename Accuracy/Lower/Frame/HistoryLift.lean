import Accuracy.Lower.Frame.HistoryMap
import Accuracy.Lower.Frame.Metric

/-!
# Deferring the physical record filters

The actual state is the product of the private filters applied to the
raw state. This equality is an identity of amplitudes with every
history retained. In particular it holds before forming an inner
product or tracing out the histories.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function

variable {k n : ℕ} {C : Protocol k n}

theorem act_one (v : State C) : act C (fun _ => 1) v = v := by
  funext ⟨r,h,y⟩
  rw [act_apply, kernel_one]
  simp [Matrix.one_apply, ite_mul]

theorem change_id (F : Oracle k) : changeRecord (T := Wire k) 1 F = F := by
  funext e
  simp [changeRecord,Matrix.one_apply,ite_smul]

theorem record_trajectory (C : Protocol k n) (F : Fills k n) (s : Fin n)
    (D : CMatrix (Private k)) (b c : Bit) :
    recordOp C (Fin k) s D (trajectory C F b c) =
      trajectory C (update F s (changeRecord D (F s))) b c := by
  funext ⟨i,h,a,y⟩
  rw [recordOp_apply, trajectory_apply C _ _ _ i h a y, lines_change, Matrix.sum_apply]
  have he (e : Private k) := trajectory_apply C F b c i (update h s e) a y
  simp only [he, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem act_trajectory_aux (C : Protocol k n) (F : Fills k n) (b c : Bit)
    (S : Finset (Fin n)) (M : PrivateFactors k n) (hM : ∀ t ∉ S, M t = 1) :
    act C M (trajectory C F b c) =
      trajectory C (fun t => changeRecord (M t) (F t)) b c := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    have he : M = fun _ => 1 := funext fun t => hM t (by simp)
    rw [he, act_one]
    simp only [change_id]
  | @insert s S hs ih =>
    let N := update M s 1
    have hN : ∀ t ∉ S, N t = 1 := by
      intro t ht
      by_cases he : t = s
      · simp [N,he]
      · simpa only [N, update_of_ne he] using hM t (by simp [ht,he])
    have he : recordOp C (Fin k) s (M s) (act C N (trajectory C F b c)) =
        act C M (trajectory C F b c) := by
      rw [act_record]
      simp [N]
    rw [← he,ih N hN, record_trajectory]
    congr 1
    funext t
    by_cases ht : t = s
    · simp [ht, N, change_id]
    · simp [ht, N]

theorem act_trajectory (C : Protocol k n) (F : Fills k n) (b c : Bit)
    (M : PrivateFactors k n) :
    act C M (trajectory C F b c) =
      trajectory C (fun t => changeRecord (M t) (F t)) b c :=
  act_trajectory_aux C F b c Finset.univ M (by simp)

namespace Location

def labels (B A : Location k n) (t : Fin n) : Geometry k :=
  if t ∈ B.slots then B.G else A.G

def filters (B A : Location k n) : PrivateFactors k n :=
  fun t => (B.labels A t).liftMatrix

variable [NeZero k]

def raw (B : Location k n) : Location k n := { B with G := Geometry.flat k }

theorem raw_family (B A : Location k n) :
    (fun t => changeRecord (T := Wire k) (B.filters A t) (B.raw.family A.raw t)) =
      B.family A := by
  funext t e
  by_cases ht : t ∈ B.slots
  · have h : t ∈ B.raw.slots := ht
    simp only [filters,labels,family,ite_eq_left ht,ite_eq_left h]
    exact (B.G.lift_kraus B.V e).symm
  · have h : t ∉ B.raw.slots := ht
    simp only [filters,labels,family,ite_eq_right ht,ite_eq_right h]
    exact (A.G.lift_kraus A.V e).symm

theorem reduced_lift (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    reduced C B A b c = act C (B.filters A) (reduced C B.raw A.raw b c) := by
  rw [reduced, reduced, compress, compress, ← act_out, act_trajectory, raw_family]
  rfl

end Location
end QuantumSwitch.Accuracy.Lower.Frame
