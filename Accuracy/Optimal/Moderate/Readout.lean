import Accuracy.Optimal.Moderate.PrivateMass

/-!
# Reading the filtered stage pattern into the exposed list

Each resolved pair replaces a zero slot in the list. The original
private register is reset to a fixed vector in all branches.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

def readSlot (C : Comb (Wire k) X Y n) (s : Fin n) (D : Geometry k) (f : Flag)
    (u : Batch C A) : Batch C A :=
  fun p => recordOp C (Fin k) s (vacate (filterBranch D f) (p.1 s))
    (entry u (update p.1 s 0) p.2.1) p.2.2

theorem readSlot_entry (s : Fin n) (D : Geometry k) (f : Flag) (u : Batch C A)
    (x : Pairs n k) (a : A) :
    entry (readSlot C s D f u) x a = recordOp C (Fin k) s
      (vacate (filterBranch D f) (x s)) (entry u (update x s 0) a) := rfl

theorem readSlot_active (s : Fin n) (D : Geometry k) (d : Bit) (u : Batch C A) :
    readSlot C s D (true,.inl d) u = (2 : ℂ)⁻¹ • release C s D d u := by
  funext ⟨x,a,r,h,z⟩
  simp only [readSlot,filter_active,Pi.smul_apply,release,resolve,recordOp_apply,
    vacate,collapse,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by split <;> simp [mul_assoc]

variable {u : Batch C A} {I : Finset (Fin n)}

theorem Before.readSlot (hu : Before b t u) (hs : s < t) (D : Geometry k) (f : Flag) :
    Before b t (Moderate.readSlot C s D f u) := by
  intro x a
  rw [readSlot_entry]
  exact recordOp_before (b := b) hs _ (hu _ a)

def Vacant (s : Fin n) (u : Batch C A) : Prop := ∀ x : Pairs n k,
  x s ≠ 0 → ∀ a, entry u x a = 0

theorem Vacant.readSlot (hu : Vacant t u) (hs : t ≠ s) (D : Geometry k) (f : Flag) :
    Vacant t (Moderate.readSlot C s D f u) := by
  intro x hx a
  rw [readSlot_entry,hu _ (by rwa [update_of_ne hs]),map_zero]

variable [Fintype A]

theorem Vacant.stageX (hu : Vacant t u) (hs : t ≠ s) (M : Matrix (Fin k × B) (Fin k × A) ℂ) :
    Vacant t (Moderate.stageX s M u) := by
  intro x hx a
  rw [stageX_entry]
  exact Finset.sum_eq_zero fun b _ => by rw [hu _ (by rwa [update_of_ne hs]),smul_zero]

def readMass (s : Fin n) (u : Batch C A) :=
  ∑ h : ExceptAt s (Pair k), ∑ a, weight (entry u (fill s 0 h) a)

omit [NeZero k] in
theorem batch_weight (s : Fin n) (u : Batch C A) :
    weight u = ∑ h : ExceptAt s (Pair k), ∑ a, ∑ i, weight (entry u (fill s i h) a) := by
  rw [sheet_weight,sum_fill s]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Fintype.sum_prod_type _)

theorem readMass_le (s : Fin n) (u : Batch C A) : readMass s u ≤ weight u := by
  rw [batch_weight s]
  exact Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun a _ =>
    Finset.single_le_sum (f := fun i => weight (entry u (fill s i h) a))
      (fun _ _ => weight_nonneg _) (Finset.mem_univ 0)

theorem Vacant.readMass (hu : Vacant s u) : Moderate.readMass s u = weight u := by
  rw [batch_weight s]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    intro i _ hi
    rw [hu _ (by rwa [fill_self]),weight_zero]

theorem readSlot_sum (s : Fin n) (D : Geometry k) (u : Batch C A) :
    ∑ f, weight (readSlot C s D f u) = readMass s u := by
  simp only [batch_weight s,readSlot_entry,fill_self,update_fill]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => vacate_weight D s _

variable [DecidableEq A] [DecidableEq (Space C (Private k) (Fin k))]

theorem readSlot_avg (whole : Bool) (hs : s ∉ I) (D : Geometry k) (f : Flag) (u : Batch C A) :
    averaging whole I (readSlot C s D f u) = readSlot C s D f (averaging whole I u) := by
  funext ⟨x,a,z⟩
  change entry (averaging whole I _) x a z = entry (readSlot _ _ _ _ _) x a z
  simp only [entry_avg,readSlot_entry,shuffle_fix whole _ hs,shuffle_update whole _ hs,
    map_smul,map_sum]


end QuantumSwitch.Accuracy.Optimal.Moderate
