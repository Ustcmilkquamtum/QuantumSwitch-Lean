import Accuracy.Optimal.Precision.Pin

/-!
# Transposing the two joint endpoint rotations through a marked Bell pair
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

variable {q R : ℕ}

theorem atSite_lone {D : Type} [DecidableEq D] (s : Fin q) (A : CMatrix D) :
    kernel (lone s A) = atSite s A := by
  ext u v
  rw [kernel,Matrix.of_apply,atSite,Words.tensor_entry]
  exact Finset.prod_congr rfl fun t _ => by
    by_cases h : t = s <;> simp [lone,h]

def markSite (s : Fin q) (K : ℕ) (B : ℝ) (Z : CMatrix (Pair k)) :=
  atSite s (aProbe K B 0 1 Z)

theorem mark_linear (s : Fin q) (K : ℕ) (B : ℝ) :
    ∃ L : CMatrix (Pair k) →ₗ[ℂ] CMatrix (Tape k q),
      ∀ Z, L Z = markSite s K B Z := by
  refine ⟨{ toFun := markSite s K B
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro D E
    ext x y
    simp only [markSite,atSite_entry,Matrix.add_apply,← add_mul]
    cases h : x s <;> cases g : y s <;>
      simp [aProbe,expose,move,mul_add,ite_add_ite]
  · intro z D
    ext x y
    simp only [markSite,atSite_entry,Matrix.smul_apply,smul_eq_mul,← mul_assoc]
    cases h : x s <;> cases g : y s <;>
      simp [aProbe,expose,move_scale,smul_eq_mul,mul_left_comm]

theorem oriented_site (s : Fin q) (O : Angles k K) (B : ℝ) (a : Tag K) (p r : Pair k) :
    (∑ i, ∑ j, ((O a.1).val i p * conj ((O a.2).val j r)) • markSite s K B (unit i j)) =
      markSite s K B ((O a.1).val * unit p r * (O a.2).valᴴ) := by
  obtain ⟨L,hL⟩ := mark_linear (k := k) s K B
  simp only [← hL,← map_smul,← map_sum,units_expand]

theorem orient_entry (O : Angles k K) (a : Tag K) (i j p r : Pair k) :
    ((orient O a 0)ᴴ * unit i j * (orient O a 1)) p r =
      (O a.1).val i p * conj ((O a.2).val j r) := by
  simp [orient,Matrix.mul_apply,unit,Matrix.single_apply,mul_ite,ite_mul,ite_and]

namespace Recording

variable (P : Recording k K q) (E : Register)

def transfer (B : ℝ) (s : Fin q) : CMatrix (P.Output E) :=
  ∑ i, ∑ j, P.pin E (markSite s K B (unit i j)) (unit i j)

theorem pin_mul (W M : CMatrix (Tape k q)) (A D : CMatrix (Pair k)) :
    P.pin E W A * P.pin E M D = P.pin E (W * M) (A * D) := by
  simp only [pin,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem pin_adjoint (W : CMatrix (Tape k q)) (A : CMatrix (Pair k)) :
    (P.pin E W A)ᴴ = P.pin E Wᴴ Aᴴ := by
  simp only [pin,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem rotate_transfer (O : Angles k K) (B : ℝ) (a : Tag K) (s : Fin q) :
    (P.pin E 1 (orient O a 0))ᴴ * P.transfer E B s * P.pin E 1 (orient O a 1) =
      ∑ p, ∑ r, P.pin E (markSite s K B ((O a.1).val * unit p r * (O a.2).valᴴ)) (unit p r) := by
  simp only [transfer,Matrix.mul_sum,Matrix.sum_mul,pin_adjoint,
    pin_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext ⟨t,m,d,p⟩ ⟨u,n,e,r⟩
  simp only [Matrix.sum_apply,pin,Matrix.kroneckerMap_apply,orient_entry]
  have hh := congrArg (fun M => M t u) (oriented_site s O B a p r)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit] at hh
  simp [unit,Matrix.single_apply,mul_ite,ite_and]
  rw [← hh]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
