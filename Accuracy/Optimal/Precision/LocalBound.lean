import Accuracy.Optimal.Precision.AfterA
import Accuracy.Optimal.Moments.SymbolNorm

/-!
# Elementary operator estimates used by the chronological rows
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

open Moments Shared

namespace LocalBound

section Generic

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {a : ℝ} {M : Matrix Y X ℂ}

theorem place [DecidableEq X] [DecidableEq Y] {U : Matrix I Y ℂ} {V : Matrix J X ℂ}
    (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) (ha : 0 ≤ a) (h : Bound a M) :
    Bound a (U*M*Vᴴ) := by
  have hr := (iso_bound hv).adjoint (by norm_num)
  simpa using hr.comp (h.comp (iso_bound hu) (by norm_num)) (by simpa using ha)

theorem restrain [DecidableEq I] [DecidableEq J] {U : Matrix Y I ℂ} {V : Matrix X J ℂ}
    (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) (ha : 0 ≤ a) (h : Bound a M) :
    Bound a (Uᴴ*M*V) := by
  have hl := (iso_bound hu).adjoint (by norm_num)
  simpa using (iso_bound hv).comp (h.comp hl (by norm_num)) (by simpa using ha)

theorem at_site [DecidableEq X] {q : ℕ} (s : Fin q) {D : CMatrix X}
    (ha : 0 ≤ a) (h : Bound (a^2) D) :
    Bound (a^2) (atSite s D) := by
  exact (Bound.of_norm _).mono
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_site s D).trans (h.norm_le ha)) 2)

theorem single [DecidableEq X] [DecidableEq Y] (x : X) (y : Y) :
    Bound 1 (Matrix.single y x (1:ℂ)) := by
  intro v
  have hh : (Matrix.single y x (1:ℂ)) *ᵥ v = fun z => if y = z then v x else 0 := by
    funext z
    simp [Matrix.mulVec,dotProduct,Matrix.single_apply,ite_and,ite_mul,Finset.sum_ite_irrel]
  rw [hh,one_mul]
  simp only [weight,apply_ite (‖·‖),ite_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem tensor [DecidableEq X] [DecidableEq I] {A : CMatrix X} {B : CMatrix I}
    {b : ℝ} (h : Bound a A) (g : Bound b B) (ha : 0 ≤ a) :
    Bound (a*b) (A ⊗ₖ B) := by
  simpa [← Matrix.mul_kronecker_mul] using
    (g.tensor_left (Z := X)).comp (h.tensor_right (Z := I)) ha

theorem block [DecidableEq I] (A : I → CMatrix X) (h : ∀ i, Bound a (A i)) :
    Bound a (Matrix.of fun u v : X × I => if u.2 = v.2 then A u.2 u.1 v.1 else 0) := by
  intro v
  rw [weight_prod_right,weight_prod_right v,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul] using! h i (fun x => v (x,i))

end Generic

variable {a : ℝ}

theorem unitEntry_bound (p : Pair k) : Bound 1 (columnUnit p) := by
  have he : columnUnit p = Matrix.single p.1 p.2 (1:ℂ) := by
    ext x y
    rcases p with ⟨i,j⟩
    simp [columnUnit,unitEntry,Matrix.single_apply]
  rw [he]
  exact single _ _

theorem moving (c d : Bit) {D : CMatrix (Pair k)} (h : Bound a D) (ha : 0 ≤ a) :
    Bound a (move c d D) := by
  let U (b : Bit) := BasisMap.send (fun x : Pair k => (b,x))
  have hi (b : Bit) : (U b)ᴴ * U b = 1 :=
    BasisMap.iso (fun _ _ he => (Prod.mk.inj he).2)
  have he : move c d D = U c * D * (U d)ᴴ := by
    ext ⟨w,x⟩ ⟨z,y⟩
    simp [move,U,BasisMap.send,Matrix.mul_apply,ite_and,ite_mul,mul_ite,Finset.sum_ite_irrel,
      apply_ite star]
    split_ifs <;> rfl
  rw [he]
  exact place (hi _) (hi _) ha h

theorem exposed {D : CMatrix (Record k)} (h : Bound a D) (ha : 0 ≤ a) :
    Bound a (expose D) := by
  let U := BasisMap.send (some : Record k → Release k)
  have hi : Uᴴ * U = 1 := BasisMap.iso (Option.some_injective _)
  have he : expose D = U * D * Uᴴ := by
    ext (w|w) (z|z) <;> simp [expose,U,BasisMap.send,Matrix.mul_apply,
      ite_mul,mul_ite,apply_ite star]
  rw [he]
  exact place hi hi ha h

end LocalBound

end QuantumSwitch.Accuracy.Optimal.Precision
