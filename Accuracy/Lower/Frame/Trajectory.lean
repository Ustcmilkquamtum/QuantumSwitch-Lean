import Accuracy.Lower.Frame.Visible
import Accuracy.Lower.Frame.Motion
import Accuracy.Lower.Frame.VectorD
import Accuracy.Lower.Frame.ProductRule

/-!
# The trajectory on a Bell input

Each location consists of a set of physical occurrences of a single
channel. Vary the frame at all occurrences in the first set, holding
the other set fixed. The derivative formula below is pointwise in the
retained query records.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ}

abbrev Fills (k n : ℕ) := Family (Wire k) (Private k) n
abbrev Amplitudes (C : Protocol k n) := Space C (Private k) (Fin k) → ℂ

def trajectory (C : Protocol k n) (F : Fills k n) (b a : Bit) : Amplitudes C :=
  bell k • ∑ i : Fin k, atom C F i (b,0,a,i)

theorem trajectory_apply (C : Protocol k n) (F : Fills k n) (b a : Bit)
    (i : Fin k) (h : Fin n → Private k) (u : C.env) (y : Visible k) :
    trajectory C F b a (i,h,u,y) = bell k * lines C F h u y (b,0,a,i) := by
  simp [trajectory, atom]

theorem trajectory_mem (C : Protocol k n) (base : Base (Wire k) (Private k) n) (b a : Bit) :
    trajectory C base.family b a ∈ sector C (Fin k) (base.before 0) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact atom_mem (fun _ _ => rfl) _ _

theorem trajectory_step (C : Protocol k n) (base : Base (Wire k) (Private k) n)
    (b a : Bit) (s : Fin n) (U : Oracle k) :
    (trajectory C (update base.family s U) b a, trajectory C base.family b a) ∈
      replacement C (Fin k) base s U := by
  unfold trajectory
  change bell k • (∑ i : Fin k, atom C (update base.family s U) i (b,0,a,i),
    ∑ i : Fin k, atom C base.family i (b,0,a,i)) ∈ _
  apply Submodule.smul_mem
  rw [pair_sum]
  apply Submodule.sum_mem
  intro i _
  exact replacement_atom (C := C) (b := base) (A := base.family) (s := s)
    (fun _ _ => rfl) i (b,0,a,i) U

theorem trajectory_zero (C : Protocol k n) (F : Fills k n) (b a : Bit) (s : Fin n) :
    trajectory C (update F s 0) b a = 0 := by
  simp only [trajectory, atom_zero_at, Finset.sum_const_zero, smul_zero]

theorem trajectory_weight [NeZero k] (C : Protocol k n) (base : Base (Wire k) (Private k) n)
    (b a : Bit) : weight (trajectory C base.family b a) = 1 := by
  have hg := gram_one C base.family base.family base.iso
  have he (i : Fin k) : weight (atom C base.family i (b,0,a,i)) = 1 := by
    apply Complex.ofReal_injective
    rw [← overlap_self, atom_pair, ite_eq_left rfl, hg]
    simp
  rw [trajectory, weight_scale, weight_sum, bell_norm_sq]
  · simp [he, NeZero.ne k]
  · intro i _ j _ hij
    rw [atom_pair, ite_eq_right hij]

namespace Location

def frame (B : Location k n) (V : Basis k) : Location k n := {B with V := V}

def family (B A : Location k n) : Fills k n :=
  fun s => if s ∈ B.slots then B.G.kraus B.V else A.G.kraus A.V

def change (B : Location k n) (c d : Bit) (r : Pair k) : Fills k n :=
  fun s => if s ∈ B.slots then B.G.slope B.V c d r else 0

def delta (C : Protocol k n) (B A : Location k n) (b a c d : Bit) (r : Pair k) :
    Amplitudes C :=
  ∑ s ∈ B.slots, trajectory C (update (B.family A) s (B.G.slope B.V c d r)) b a

theorem delta_eq (C : Protocol k n) (B A : Location k n) (b a c d : Bit) (r : Pair k) :
    (∑ s, trajectory C (update (B.family A) s (B.change c d r s)) b a) =
      delta C B A b a c d r := by
  rw [delta, ← Finset.sum_subset (Finset.subset_univ B.slots)
    (f := fun s => trajectory C (update (B.family A) s (B.change c d r s)) b a)]
  · exact Finset.sum_congr rfl fun s hs => by simp [change,hs]
  · exact fun s _ hs => by simp [change,hs,trajectory_zero]

variable [NeZero k]

def base (B A : Location k n) : Base (Wire k) (Private k) n where
  family := B.family A
  iso s := by
    by_cases hs : s ∈ B.slots
    · simp only [family, ite_eq_left hs]; exact B.G.kraus_isometry B.V
    · simp only [family, ite_eq_right hs]; exact A.G.kraus_isometry A.V

theorem fits_first (B A : Location k n) : B.Fits (B.base A) := by
  intro s hs
  exact ite_eq_left hs

theorem fits_second {B A : Location k n} (hBA : Disjoint B.slots A.slots) :
    A.Fits (B.base A) := by
  intro s hs
  exact ite_eq_right (fun h => Finset.disjoint_left.mp hBA h hs)

def motion (C : Protocol k n) (B A : Location k n) (b a c d : Bit)
    (P : CMatrix (Pair k)) : Motion (B.base A) B c d P (trajectory C (B.family A) b a) where
  resp := fun s l => trajectory C (update (B.family A) s (B.G.vary B.V c d P l)) b a
  step := fun s _ l => trajectory_step C (B.base A) b a s (B.G.vary B.V c d P l)

theorem family_deriv (B A : Location k n) (c d : Bit) (r : Pair k)
    (s : Fin n) (e : Private k) (x y : Target k) :
    Haar.HasD (c,r.1) (d,r.2) (fun V => (B.frame V).family A s e x y)
      (fun V => (B.frame V).change c d r s e x y)
      (fun V => (B.frame V).change d c r.swap s e x y) := by
  by_cases hs : s ∈ B.slots
  · have hf (V : Basis k) : (B.frame V).family A s = B.G.kraus V := ite_eq_left hs
    have hd (V : Basis k) (c d : Bit) (r : Pair k) :
        (B.frame V).change c d r s = B.G.slope V c d r := ite_eq_left hs
    simp_rw [hf, hd]
    exact B.G.slope_entry c d r.1 r.2 e x y
  · have hf (V : Basis k) : (B.frame V).family A s = A.G.kraus A.V := ite_eq_right hs
    have hd (V : Basis k) (c d : Bit) (r : Pair k) :
        (B.frame V).change c d r s = 0 := ite_eq_right hs
    simp_rw [hf, hd]
    exact Haar.HasD.const _ _ _

theorem trajectory_deriv (C : Protocol k n) (B A : Location k n) (b a c d : Bit)
    (r : Pair k) :
    VectorD (c,r.1) (d,r.2)
      (fun V => trajectory C ((B.frame V).family A) b a)
      (fun V => delta C (B.frame V) A b a c d r)
      (fun V => delta C (B.frame V) A b a d c r.swap) := by
  intro z
  let F s V := (B.frame V).family A s
  let D s V := (B.frame V).change c d r s
  let H s V := (B.frame V).change d c r.swap s
  have he := (Haar.HasD.sum (Finset.univ (α := Fin k)) fun i _ =>
    atom_deriv C F D H (B.family_deriv A c d r) i (b,0,a,i) z).const_mul (bell k)
  simp only [← delta_eq, trajectory, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply he.congr <;> intro V <;> rw [Finset.sum_comm, Finset.mul_sum]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
