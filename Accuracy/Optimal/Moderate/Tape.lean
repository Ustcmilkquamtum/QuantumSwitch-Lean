import Accuracy.Optimal.Moderate.Deferred

/-!
# Marking factors of the postponed metric

Each slot can receive a matrix unit at most once. A second formal
derivative at the same slot vanishes. Insertions at different
positions commute, including insertions of opposite orientations.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {C : Protocol k n} {t s : Fin n}
  {X Y : Finset (Fin n)} {A B : Location k n}

abbrev Stamp (k : ℕ) := Record k × Record k
abbrev Tape (k n : ℕ) := Fin n → Option (Stamp k)
abbrev RecordOp (k n : ℕ) := Module.End ℂ (Tape k n → ℂ)
abbrev BlockOp (k n : ℕ) := Matrix (Pair k) (Pair k) (RecordOp k n)

def emptyTape (k n : ℕ) : Tape k n := fun _ => none

def matrixUnit (r : Stamp k) : CMatrix (Private k) :=
  Matrix.single (.inl r.1) (.inl r.2) 1

def stamp (t : Fin n) (r : Stamp k) : RecordOp k n where
  toFun f z := if z t = none then f (update z t (some r)) else 0
  map_add' _ _ := by funext z; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext z; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem stamp_apply (t : Fin n) (r : Stamp k) (f : Tape k n → ℂ) (z : Tape k n) :
    stamp t r f z = if z t = none then f (update z t (some r)) else 0 := rfl

theorem stamp_same (t : Fin n) (a b : Stamp k) : stamp t a * stamp t b = 0 := by
  ext f z
  simp [Module.End.mul_apply,stamp_apply]

theorem stamp_comm (t s : Fin n) (a b : Stamp k) : Commute (stamp t a) (stamp s b) := by
  by_cases h : t = s
  · subst s
    exact (stamp_same t a b).trans (stamp_same t b a).symm
  show _ * _ = _ * _
  ext f z
  simp only [Module.End.mul_apply,stamp_apply,update_of_ne h,update_of_ne (Ne.symm h),update_comm h]
  split_ifs <;> rfl

structure Letter where
  face : Bit
  adj : Bool
  deriving DecidableEq

namespace Letter

def direct (a : Bit) (r j : Pair k) : Stamp k :=
  ((a,j.1,r.1),(1-a,r.2,j.2))

def entry (d : Letter) (r j : Pair k) : Stamp k :=
  if d.adj then (direct d.face j r).swap else direct d.face r j

def slots (d : Letter) (X Y : Finset (Fin n)) := if d.face = 0 then X else Y

def block (d : Letter) (X Y : Finset (Fin n)) : BlockOp k n :=
  Matrix.of fun r j => ∑ t ∈ d.slots X Y, stamp t (d.entry r j)

def flip (d : Letter) : Letter := ⟨d.face,!d.adj⟩

theorem flip_entry (d : Letter) (r j : Pair k) : d.flip.entry r j = (d.entry j r).swap := by
  cases d with
  | mk a b => cases b <;> rfl

theorem block_comm (d : Letter) (X Y : Finset (Fin n)) (r j : Pair k) (t : Fin n)
    (e : Stamp k) :
    Commute (d.block X Y r j) (stamp t e) := by
  show _ * _ = _ * _
  rw [block,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => stamp_comm _ _ _ _

end Letter

abbrev plusA : Letter := ⟨0,false⟩
abbrev plusB : Letter := ⟨1,false⟩
abbrev minusA : Letter := ⟨0,true⟩
abbrev minusB : Letter := ⟨1,true⟩

def traceFactors (Z : Fin n → CMatrix (Pair k)) (z : Tape k n) : PrivateFactors k n :=
  fun t => (z t).elim (metric (Z t)) matrixUnit

def pairMetrics (Y : Finset (Fin n)) (Z W : CMatrix (Pair k)) (t : Fin n) :=
  if t ∈ Y then W else Z

def readTape (C : Protocol k n) (c : Array2 k (RawIndex C))
    (Z : Fin n → CMatrix (Pair k)) (r j : Pair k) (z : Tape k n) : ℂ :=
  ∑ a, c a r j * kernel (traceFactors Z z) a.1.1 a.2


end QuantumSwitch.Accuracy.Optimal.Moderate
