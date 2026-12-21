import Accuracy.Optimal.Moderate.Active
import Accuracy.Optimal.Moderate.Inactive

/-! # Projection on both correct visible sectors, including the inert one -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {C : Protocol k n} {p ε : ℝ}
    {hp : 0 ≤ p} {hu : p ≤ 1} {A B : Location k n}

def rest (k : ℕ) [NeZero k] (b c : Bit) : CMatrix (Visible k) :=
  Matrix.of fun x y => if x = inert k b c ∧ y = inert k b c then 1 else 0

theorem rest_adj (k : ℕ) [NeZero k] (b c : Bit) : (rest k b c)ᴴ = rest k b c := by
  ext x y
  simp [rest,and_comm]

theorem rest_sq (k : ℕ) [NeZero k] (b c : Bit) : rest k b c * rest k b c = rest k b c := by
  ext x y
  simp [Matrix.mul_apply,rest,ite_and,mul_ite]
  split_ifs <;> rfl

theorem rest_other (k : ℕ) [NeZero k] (b : Bit) {c d : Bit} (hcd : c ≠ d) :
    rest k b c * rest k b d = 0 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = inert k b c
  · subst z
    simp [rest,inert,hcd]
  · simp [rest,hz]

theorem rest_proj (b : Bit) (V : Basis k) (c d : Bit) : rest k b c * proj b V d = 0 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = inert k b c
  · subst z
    simp [proj_apply,physical,out,inert]
  · simp [rest,hz]

theorem proj_rest (b : Bit) (V : Basis k) (c d : Bit) : proj b V c * rest k b d = 0 := by
  have h := congrArg Matrix.conjTranspose (rest_proj b V d c)
  rwa [Matrix.conjTranspose_mul,rest_adj,proj_adjoint,Matrix.conjTranspose_zero] at h

def quiet (C : Protocol k n) (b c : Bit) :=
  outMap C (Private k) (Fin k) (rest k b c)

def keep (C : Protocol k n) (b : Bit) (V : Basis k) (c : Bit) :=
  inFrame C b V c + quiet C b c

def error (C : Protocol k n) (b : Bit) (V : Basis k) (c : Bit) (v : State C) :=
  v - keep C b V c v

theorem keep_self (b : Bit) (V : Basis k) (c : Bit) (u v : State C) :
    overlap u (keep C b V c v) = overlap (keep C b V c u) v := by
  rw [keep,LinearMap.add_apply,LinearMap.add_apply,overlap_add_right,overlap_add_left,
    inFrame,quiet,outMap_pair,outMap_pair,proj_adjoint,rest_adj]

theorem keep_twice (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    keep C b V c (keep C b V c v) = keep C b V c v := by
  simp only [keep,LinearMap.add_apply,map_add,inFrame,quiet,outMap_comp,proj_sq,rest_sq,
    rest_proj,proj_rest,outMap_zero,zero_add,add_zero]

theorem keep_other (b : Bit) (V : Basis k) {c d : Bit} (hcd : c ≠ d) (v : State C) :
    keep C b V c (keep C b V d v) = 0 := by
  simp only [keep,LinearMap.add_apply,map_add,inFrame,quiet,outMap_comp,proj_zero b V hcd,
    rest_other k b hcd,rest_proj,proj_rest,outMap_zero,zero_add]

theorem keep_weight (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    weight (keep C b V c v) = weight (compress C b V c v) + weight (quiet C b c v) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← overlap_self,← overlap_self,← overlap_self,compress_pair,
    ← keep_self,keep_twice,keep_self,keep,LinearMap.add_apply,overlap_add_left,quiet,
    outMap_pair (C := C) (rest k b c),rest_adj,outMap_comp,rest_sq]

theorem error_weight (b : Bit) (V : Basis k) (c : Bit) (v : State C) :
    weight (error C b V c v) =
      weight v - (weight (compress C b V c v) + weight (quiet C b c v)) := by
  rw [← keep_weight]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← overlap_self,← overlap_self,← overlap_self,error,
    overlap_sub_left,overlap_sub_right,overlap_sub_right,keep_self b V c (keep C b V c v) v,
    keep_twice,keep_self b V c v v,sub_self,sub_zero]

theorem quiet_apply (b c : Bit) (v : State C) (i : Fin k)
    (g : Fin n → Private k) (a : C.env) (y : Visible k) :
    quiet C b c v (i,g,a,y) = if y = inert k b c then v (i,g,a,inert k b c) else 0 := by
  rw [quiet,outMap_apply (C := C)]
  by_cases hy : y = inert k b c <;> simp [rest,hy,ite_mul]

theorem quiet_test (C : Protocol k n) (F : Fills k n) (b c : Bit) :
    (test (physicalKraus C F) (probe k b c) (probe k b c) ((pick k b c)ᴴ * pick k b c)).re =
      weight (quiet C b c (trajectory C F b c)) := by
  rw [test_weight,Complex.ofReal_re]
  have he (i : Fin k) (g : Fin n → Private k) (a : C.env) :
      (∑ y, ‖quiet C b c (trajectory C F b c) (i,g,a,y)‖^2) =
      ‖(pick k b c *ᵥ runVec (physicalKraus C F) (probe k b c) (g,a)) i‖^2 := by
    have h := quiet_apply (C := C) b c (trajectory C F b c) i g a
    simp only [h,pick_apply,run_probe]
    simp [apply_ite (‖·‖),ite_pow,trajectory_apply C F b c i g a (inert k b c),physicalKraus]
  simp only [weight,Fintype.sum_prod_type,he]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Correct.error_bound (h : Correct C hp hu A B ε) (b c : Bit) :
    weight (error C b (branch b A B).V c (full C p A B b c)) ≤ 2 * ε := by
  have hm := (abs_le.mp (h.mass b c)).1
  obtain ⟨Φ,hΦ,h⟩ := h
  have hi := test_effect h.symm (ideal_map hp hu A B) hΦ (probe_weight b c) (pick_bound k b c)
  rw [pick_ideal hu,quiet_test] at hi
  rw [error_weight,full_weight C hp hu]
  unfold stripped full at *
  linarith only [hm,hi]

end QuantumSwitch.Accuracy.Optimal.Moderate
