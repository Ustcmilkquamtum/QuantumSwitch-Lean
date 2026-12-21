import Accuracy.Optimal.Moderate.TestMap

/-! # The actual derivative at every occurrence of the second label -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} [NeZero k] {p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {C : Protocol k n} {M : Machine k n}

def slotD (p : ℝ) (B : Location k n) (c d : Bit) (r : Pair k) : Fills k n :=
  fun s => if s ∈ B.slots then rawSlope B.G p B.V c d r else 0

def fullD (C : Protocol k n) (p : ℝ) (A B : Location k n) (b j c d : Bit) (r : Pair k) :
    State C :=
  ∑ s ∈ B.slots, trajectory C (update (fills p A B) s (rawSlope B.G p B.V c d r)) b j

theorem slotD_total (C : Protocol k n) (p : ℝ) (A B : Location k n) (b j c d : Bit)
    (r : Pair k) :
    (∑ s, trajectory C (update (fills p A B) s (slotD p B c d r s)) b j) =
      fullD C p A B b j c d r := by
  rw [fullD, ← Finset.sum_subset (Finset.subset_univ B.slots)
    (f := fun s => trajectory C (update (fills p A B) s (slotD p B c d r s)) b j)]
  · exact Finset.sum_congr rfl fun s hs => by simp [slotD,hs]
  · exact fun s _ hs => by simp [slotD,hs,trajectory_zero]

theorem fills_D (p : ℝ) (A B : Location k n) (c d : Bit) (r : Pair k)
    (s : Fin n) (e : Private k) (x y : Target k) :
    Haar.HasD (c,r.1) (d,r.2) (fun V => fills p A (B.frame V) s e x y)
      (fun V => slotD p (B.frame V) c d r s e x y)
      (fun V => slotD p (B.frame V) d c r.swap s e x y) := by
  by_cases hs : s ∈ B.slots
  · simp [fills,slotD,Location.frame,hs]
    exact query_entry B.G p c d _ _ _ _ _
  · simp [fills,slotD,Location.frame,hs]
    exact Haar.HasD.const _ _ _

theorem full_D (C : Protocol k n) (p : ℝ) (A B : Location k n) (b j c d : Bit)
    (r : Pair k) :
    VectorD (c,r.1) (d,r.2)
      (fun V => full C p A (B.frame V) b j)
      (fun V => fullD C p A (B.frame V) b j c d r)
      (fun V => fullD C p A (B.frame V) b j d c r.swap) := by
  intro z
  let F s V := fills p A (B.frame V) s
  let D s V := slotD p (B.frame V) c d r s
  let H s V := slotD p (B.frame V) d c r.swap s
  have he := (Haar.HasD.sum (Finset.univ (α := Fin k)) fun i _ =>
    atom_deriv C F D H (fills_D p A B c d r) i (b,0,j,i) z).const_mul (bell k)
  simp only [← slotD_total,full,trajectory,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply he.congr <;> intro V <;> rw [Finset.sum_comm, Finset.mul_sum]

theorem regular_fill (hp : 0 ≤ p) (hu : p ≤ 1) (A B : Location k n) :
    (Placing.regular hp hu A B).filling.family = fills p A B := by
  funext s
  by_cases hs : s ∈ B.slots <;> simp [Placing.regular,Placing.filling,fills,hs]

theorem Trial.fullD_eq {T : Trial M} (h : T.place = Placing.regular hp hu A B)
    (C : Protocol k n) (b j c d : Bit) (r : Pair k) :
    fullD C p A B b j c d r = ∑ s ∈ B.slots, T.varied C b j c d s r := by
  refine Finset.sum_congr rfl fun s hs => ?_
  unfold Trial.varied Trial.b Trial.p Trial.D
  rw [h,regular_fill]
  simp [Placing.regular,hs]


end QuantumSwitch.Accuracy.Optimal.Moderate
