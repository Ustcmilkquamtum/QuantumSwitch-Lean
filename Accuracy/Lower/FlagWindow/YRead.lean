import Accuracy.Lower.FlagWindow.Repack

/-!
# A single read of the Y environment retaining X as a spectator
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X Y : Register} {K D Z : Type}
  [DecidableEq D] [DecidableEq K] [DecidableEq Z] (r : D) (d : K) (u : K → ℂ)

def probe : CMatrix (Z × D × K × K) :=
  Matrix.of fun a b =>
    if a.2.1 = r ∧ a.2.2.2 = d then
      if a.1 = b.1 then if b.2.1 = r then if a.2.2.1 = b.2.2.1 then u b.2.2.2 else 0
      else 0 else 0 else 0

variable [Fintype K] [Fintype D] [Fintype Z]

theorem probe_touch (c : Comb T X Y n) (i : Fin n) (v : Space c (D × K × K) Z → ℂ)
    (z : Z) (h : Fin n → D × K × K) (y : c.env × Y) :
    touch c i (probe r d u) v (z,h,y) =
      if (h i).1 = r ∧ (h i).2.2 = d then
        ∑ b, u b * v (z,update h i (r,(h i).2.1,b),y) else 0 := by
  rw [touch_apply]
  split
  · rename_i hi
    simp [probe,hi,Fintype.sum_prod_type]
  · rename_i hi
    simp [probe,hi]

variable (F : D × K × K → CMatrix T)

omit [Fintype Z] in
theorem probe_seen (z z' : Z) (f : D) (x y : K) (i j : T) :
    seen F (probe r d u) ((z,f,x,y),i) (z',j) =
      if f = r ∧ y = d then
        if z = z' then (∑ w, u w • F (r,x,w)) i j else 0
      else 0 := by
  by_cases hf : f = r ∧ y = d
  · by_cases h : z = z' <;> simp [seen,probe,hf,h,Fintype.sum_prod_type,Matrix.sum_apply]
  · simp [seen,probe,hf]

theorem probe_action (v : Z × T → ℂ) (z : Z) (f : D) (x y : K) (i : T) :
    (seen F (probe r d u) *ᵥ v) ((z,f,x,y),i) =
      if f = r ∧ y = d then
        ((∑ w, u w • F (r,x,w)) *ᵥ fun j => v (z,j)) i else 0 := by
  by_cases hf : f = r ∧ y = d <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,probe_seen,hf]

theorem probe_weight (v : Z × T → ℂ) :
    weight (seen F (probe r d u) *ᵥ v) =
      ∑ z, ∑ x, weight ((∑ w, u w • F (r,x,w)) *ᵥ fun j => v (z,j)) := by
  simp only [weight,Fintype.sum_prod_type,probe_action]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp [apply_ite,ite_pow]
  · intro f _ hf
    simp [hf]

theorem probe_le {a : ℝ} (hf : YBound (T := T) r F a) (hu : weight u ≤ 1)
    (v : Z × T → ℂ) :
    weight (seen F (probe r d u) *ᵥ v) ≤ (a / Fintype.card K) * weight v := by
  rw [probe_weight,weight_prod v,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => hf u hu (fun j => v (z,j))

theorem probe_step {a : ℝ} {c : Comb T X Y n} {i : Fin n} {b : Base T (D × K × K) n}
    (hf : YBound (T := T) r (b.family i) a) (hu : weight u ≤ 1)
    {v : Space c (D × K × K) Z → ℂ} (hv : v ∈ sector c Z (b.before i.val)) :
    weight (touch c i (probe r d u) v) ≤ a / Fintype.card K * weight v := by
  have : Nonempty (D × K × K) := ⟨r,d,d⟩
  have h := fresh_le (probe r d u) (1 : CMatrix (Z × D × K × K)) hv
    (a := a / Fintype.card K) (fun w => by
      rw [seen_iso (b.iso i)]
      exact probe_le r d u _ hf hu w)
  rwa [touch_identity] at h

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
