import Accuracy.Optimal.Precision.Unfiltered

/-!
# A common pairing on raw and physical histories

Each public index is fixed, and each private slot has one matrix.
For the signal only one slot differs from the ordinary metric.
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

variable {n : ℕ} {C : Circuit k K n}

abbrev Vector (C : Circuit k K n) := Trace C × Pair k → ℂ

def component (C : Circuit k K n) (u : Vector C) (d : C.env) (p : Pair k) :=
  fun h => u ((h,d),p)

def between (C : Circuit k K n) (u v : Vector C) (p r : Pair k) (M : Factors k K n) : ℂ :=
  ∑ d, overlap (component C u d p) (kernel M *ᵥ component C v d r)

def transform (C : Circuit k K n) (M : Factors k K n) (u : Vector C) : Vector C :=
  fun e => (kernel M *ᵥ component C u e.1.2 e.2) e.1.1

theorem component_transform (M : Factors k K n) (u : Vector C) (d : C.env) (p : Pair k) :
    component C (transform C M u) d p = kernel M *ᵥ component C u d p := rfl

theorem between_transform (M N : Factors k K n) (u v : Vector C) (p r : Pair k) :
    between C (transform C M u) (transform C M v) p r N =
      between C u v p r (fun t => (M t)ᴴ * (N t * M t)) := by
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [component_transform,component_transform,← kernel_comp,← kernel_comp,← kernel_adjoint,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,adjoint_pair (kernel M)ᴴ,
    Matrix.conjTranspose_conjTranspose]

theorem between_id (u v : Vector C) (p r : Pair k) :
    between C u v p r (fun _ => 1) =
      ∑ e : Trace C, conj (u (e,p)) * v (e,r) := by
  rw [between,kernel_one,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.one_mulVec,overlap,component]

variable [NeZero k] [NeZero K]

theorem strip_transform (C : Circuit k K n) (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (c : Bit) :
    f C G O F (0,0) c =
      transform C (filters G) (f C (Geometry.flat k) O F (0,0) c) := by
  funext ⟨⟨h,d⟩,r⟩
  have ht := decode_history C (fills (Geometry.flat k) O F) (filters G)
    ((0,0),0,c) (upper (0,0) F c)ᴴ h d r
  rw [grid_flat] at ht
  exact ht

def read (C : Circuit k K n) (O : Angles k K) (F : Frames k K)
    (p r : Pair k) (M : Factors k K n) :=
  between C (f C (Geometry.flat k) O F (0,0) 0) (f C (Geometry.flat k) O F (0,0) 1) p r M

theorem read_moments (C : Circuit k K n) (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (p r : Pair k) :
    read C O F p r (moments (metric G)) = observed (source C G O F) F p r := by
  change _ = ∑ e : Trace C, conj (f C G O F (0,0) 0 (e,p)) * f C G O F (0,0) 1 (e,r)
  rw [← between_id (C := C),strip_transform C G O F 0,strip_transform C G O F 1,between_transform]
  simp only [Matrix.one_mul,filter_gram, read]

theorem read_adjust (C : Circuit k K n) (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (p r : Pair k) (s : Fin n) (hs : s.val % 2 = 0) :
    read C O F p r (update (moments (metric G)) s (relief p r)) =
      between C (f C G O F (0,0) 0) (f C G O F (0,0) 1) p r
      (update (fun _ => 1) s (adjust G p r)) := by
  rw [strip_transform C G O F 0,strip_transform C G O F 1,between_transform,read]
  congr 1
  funext t
  by_cases ht : t = s
  · subst t
    rw [update_self,update_self,filter_adjust G p r s hs]
  · rw [update_of_ne ht,update_of_ne ht,Matrix.one_mul,← filter_gram]

end QuantumSwitch.Accuracy.Optimal.Precision
