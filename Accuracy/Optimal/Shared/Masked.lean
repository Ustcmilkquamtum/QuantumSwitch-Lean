import Accuracy.Optimal.Shared.Mean
import Accuracy.Optimal.Shared.SubsetSym
import QuantumSwitch.Gaussian.Wishart

/-! # Gaussian pure powers on prescribed subsets -/

open Equiv Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {n : ℕ} {T : Type} [DecidableEq T]

def masked (s : Finset (Fin n)) (A : CMatrix T) : CMatrix (Words n T) :=
  Words.tensor (fun i => if i ∈ s then A else 1)

def ray (x : T → ℂ) : CMatrix T := vecMulVec x (star x)

omit [DecidableEq T] in
theorem ray_adjoint (x : T → ℂ) : (ray x)ᴴ = ray x := by
  rw [ray,conjTranspose_vecMulVec,star_star]

theorem masked_entry (s : Finset (Fin n)) (A : CMatrix T) (u v : Words n T) :
    masked s A u v =
      (∏ t : s, A (u t) (v t)) * (if ∀ t, t ∉ s → u t = v t then 1 else 0) := by
  rw [masked,Words.tensor_entry,← Finset.prod_mul_prod_compl s]
  congr 1
  · rw [← Finset.prod_subtype s (fun _ => Iff.rfl) (fun i => A (u i) (v i))]
    exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · have he (i : Fin n) (hi : i ∈ sᶜ) :
        (if i ∈ s then A else 1) (u i) (v i) = if u i = v i then 1 else 0 := by
      rw [ite_eq_right (Finset.mem_compl.mp hi),Matrix.one_apply]
    rw [Finset.prod_congr rfl he,Finset.prod_boole]
    simp

theorem masked_ray_entry (s : Finset (Fin n)) (x : T → ℂ) (u v : Words n T) :
    masked s (ray x) u v =
      (∏ t : s, conj (x (v t)) * x (u t)) * (if ∀ t, t ∉ s → u t = v t then 1 else 0) := by
  rw [masked_entry]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem masked_adjoint (s : Finset (Fin n)) (A : CMatrix T) :
    (masked s A)ᴴ = masked s Aᴴ := by
  rw [masked,Words.tensor_adjoint,masked]
  congr 1
  funext i
  split <;> simp

variable [Fintype T]

theorem masked_mul (s : Finset (Fin n)) (A B : CMatrix T) :
    masked s A * masked s B = masked s (A * B) := by
  rw [masked,masked,Words.tensor_mul,masked]
  congr 1
  funext i
  split <;> simp

theorem masked_ray_int (s : Finset (Fin n)) :
    intMat (standard T) (fun x => masked s (ray x)) := by
  intro u v
  simp_rw [masked_ray_entry]
  exact (word_integrable' (fun t : s => v t) (fun t : s => u t)).mul_const _

theorem masked_sym_entry (s : Finset (Fin n)) (u v : Words n T) (g : Perm s) :
    matchWeight (fun t : s => v t) (fun t : s => u t) g *
      (if ∀ t, t ∉ s → u t = v t then 1 else 0) = wires T n (Perm.ofSubtype g) u v := by
  rw [weight_unique,wires_apply]
  have he : u = v ∘ (Perm.ofSubtype g).symm ↔
      (fun t : s => u t) = (fun t : s => v (g⁻¹ t)) ∧ (∀ t, t ∉ s → u t = v t) := by
    change u = v ∘ ((Perm.ofSubtype g)⁻¹ : Perm (Fin n)) ↔ _
    rw [← map_inv]
    constructor
    · rintro rfl
      constructor
      · funext i
        rw [Function.comp_apply,Perm.ofSubtype_apply_of_mem _ i.property]
      · intro i hi
        rw [Function.comp_apply,Perm.ofSubtype_apply_of_not_mem _ hi]
    · rintro ⟨ha,hb⟩
      funext i
      rw [Function.comp_apply]
      by_cases hi : i ∈ s
      · rw [Perm.ofSubtype_apply_of_mem _ hi]
        exact congrFun ha ⟨i,hi⟩
      · rw [Perm.ofSubtype_apply_of_not_mem _ hi,hb i hi]
  simp only [he,ite_and,ite_mul,one_mul,zero_mul]

theorem masked_ray_gaussian (s : Finset (Fin n)) :
    meanMat (standard T) (fun x => masked s (ray x)) =
      (s.card.factorial : ℂ) • subsetSym (wires T n) s := by
  have he : Fintype.card (Perm s) = s.card.factorial := by
    rw [Fintype.card_perm,Fintype.card_coe]
  rw [subsetSym,he,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  ext u v
  rw [meanMat_apply]
  simp_rw [masked_ray_entry]
  rw [integral_mul_const,wick_term (fun i : s => v i) (fun i : s => u i),
    Finset.sum_mul,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun g _ => masked_sym_entry s u v g

end QuantumSwitch.Accuracy.Optimal.Shared
