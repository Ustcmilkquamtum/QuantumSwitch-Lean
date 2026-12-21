import Accuracy.Optimal.Moderate.Local

/-!
# Private reading and memory updates in wave coordinates
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

abbrev Wired (C : Protocol k n) (A : Type) := Wave n (Fin k) (Rest C A)

abbrev wire (C : Protocol k n) (A : Type) : Batch C A ≃ₗ[ℂ] Wired C A :=
  wave (organize C A)

def three (C : Protocol k n) (t s : Fin n) (u : Batch C A) : Batch C A :=
  (wire C A).symm (triple t s (wire C A u))

theorem three_weight [Fintype A] (t s : Fin n) (u : Batch C A) :
    weight (three C t s u) = weight (triple t s (wire C A u)) := by
  rw [← wave_weight (organize C A) (three C t s u)]
  exact congrArg weight ((wire C A).apply_symm_apply _)

def wireStage (C : Protocol k n) (s : Fin n) [Fintype A] (M : Matrix (Fin k × B) (Fin k × A) ℂ) :
    Wired C A →ₗ[ℂ] Wired C B :=
  localOp s (fun x z a => M (x.1,z.1) a) (fun x z a => ((a.1,x.2),a.2,z.2))

theorem wire_stage [Fintype A] (s : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (u : Batch C A) :
    wire C B (stageX s M u) = wireStage C s M (wire C A u) := by
  funext ⟨x,b,h,z,c,i,d⟩
  simp only [wire,wave_apply,wireStage,localOp,LinearMap.coe_mk,AddHom.coe_mk,
    at_setPair,setPair_ref,setPair_target,stageX]
  rfl

theorem three_stage [Fintype A] (ht : t ≠ i) (hs : s ≠ i)
    (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    three C t s (stageX i M u) = stageX i M (three C t s u) := by
  have hh : LocalAt i (wireStage C i M) := localOp_cell _ _ _
  apply (wire C B).injective
  rw [three,LinearEquiv.apply_symm_apply,wire_stage,wire_stage,three,
    LinearEquiv.apply_symm_apply,hh.triple ht hs]

variable [NeZero k]

def wireRead (C : Protocol k n) (A : Type) (s : Fin n) (D : Geometry k) (f : Flag) :
    Wired C A →ₗ[ℂ] Wired C A :=
  localOp s (fun x z a => vacate (filterBranch D f) x (z.2.1 s) a)
    (fun _ z a => (0,z.1,update z.2.1 s a,z.2.2))

theorem wire_read (s : Fin n) (D : Geometry k) (f : Flag) (u : Batch C A) :
    wire C A (readSlot C s D f u) = wireRead C A s D f (wire C A u) := by
  funext ⟨x,b,h,z,c,i,d⟩
  simp only [wire,wave_apply,wireRead,localOp,LinearMap.coe_mk,AddHom.coe_mk,
    at_setPair,setPair_ref,setPair_target,readSlot]
  exact recordOp_apply s (vacate (filterBranch D f) (atPair x s)) _ _ _ _

theorem three_read (ht : t ≠ i) (hs : s ≠ i)
    (D : Geometry k) (f : Flag) (u : Batch C A) :
    three C t s (readSlot C i D f u) = readSlot C i D f (three C t s u) := by
  have hh : LocalAt i (wireRead C A i D f) := localOp_cell _ _ _
  apply (wire C A).injective
  rw [three,LinearEquiv.apply_symm_apply,wire_read,wire_read,three,
    LinearEquiv.apply_symm_apply,hh.triple ht hs]


end QuantumSwitch.Accuracy.Optimal.Moderate
