import Accuracy.Optimal.Shared.RowTail

/-!
# Averaging the location of one distinguished tensor factor

For v at site i and u at every other site, the symmetric projection
is the average over all possible locations of v. The matrix element
of this identity gives the mixed moment for the directional tail.
-/

open Equiv Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} {n : ℕ}

def productKet (f : Fin n → T → ℂ) : Words n T → ℂ :=
  fun x => ∏ i, f i (x i)

def picked (i : Fin n) (u v : T → ℂ) : Words n T → ℂ :=
  productKet (fun t => if t = i then v else u)

theorem productKet_ray (n : ℕ) (u : T → ℂ) :
    wordPower n (ray u) = ray (productKet (fun _ : Fin n => u)) := by
  ext x y
  simp only [wordPower,Words.tensor_entry,ray,vecMulVec_apply,Pi.star_apply,productKet,
    Finset.prod_mul_distrib,star_prod]

variable [Fintype T]

theorem productKet_dot (f g : Fin n → T → ℂ) :
    star (productKet f) ⬝ᵥ productKet g = ∏ i, star (f i) ⬝ᵥ g i := by
  simp only [dotProduct,productKet,Pi.star_apply,star_prod,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem picked_self (i : Fin n) {u : T → ℂ} (hu : lengthSq u = 1) (v : T → ℂ) :
    star (picked i u v) ⬝ᵥ picked i u v = (lengthSq v : ℂ) := by
  rw [picked,productKet_dot,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl,← lengthSq_inner]
  intro j _ hj
  rw [ite_eq_right hj,← lengthSq_inner,hu,Complex.ofReal_one]

theorem picked_other {i j : Fin n} (hij : j ≠ i) {u : T → ℂ}
    (hu : lengthSq u = 1) (v : T → ℂ) :
    star (picked i u v) ⬝ᵥ picked j u v = ((‖star u ⬝ᵥ v‖^2 : ℝ) : ℂ) := by
  rw [picked,picked,productKet_dot,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ite_eq_left rfl,ite_eq_right hij.symm,
    Finset.prod_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ j⟩),
    ite_eq_left rfl,ite_eq_right hij]
  · rw [Complex.sq_norm,← Complex.mul_conj]
    have he : (starRingEnd ℂ) (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
      rw [starRingEnd_apply,star_dotProduct,star_star,dotProduct_comm]
    rw [he,mul_comm]
  intro t ht htj
  rw [ite_eq_right (Finset.mem_erase.mp ht).1,ite_eq_right htj,← lengthSq_inner,hu,
    Complex.ofReal_one]

theorem picked_pure (i : Fin (n+1)) (u v w : T → ℂ) :
    star (productKet (fun _ : Fin (n+1) => w)) ⬝ᵥ picked i u v =
      (star w ⬝ᵥ v) * (star w ⬝ᵥ u)^n := by
  rw [picked,productKet_dot,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ite_eq_left rfl]
  congr 1
  have he : (Finset.univ.erase i).card = n := by simp
  rw [Finset.prod_eq_pow_card (b := star w ⬝ᵥ u),he]
  exact fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

variable [DecidableEq T]

theorem wires_picked (g : Perm (Fin n)) (i : Fin n) (u v : T → ℂ) :
    wires T n g *ᵥ picked i u v = picked (g i) u v := by
  funext x
  rw [wires_mul,picked,picked,productKet,productKet]
  exact Fintype.prod_equiv g _ _ fun t => by simp only [g.injective.eq_iff,Function.comp_apply]

theorem picked_all (u v : T → ℂ) :
    SymmetricOn (wires T n) 1 Finset.univ (∑ i : Fin n, picked i u v) := by
  intro i _ j _ _
  rw [S,one_smul,mulVec_sum]
  simp_rw [wires_picked]
  exact Equiv.sum_comp (swap i j) (fun t => picked t u v)

theorem picked_swap (i j : Fin n) (u v : T → ℂ) :
    subsetSym (wires T n) Finset.univ *ᵥ picked i u v =
      subsetSym (wires T n) Finset.univ *ᵥ picked j u v := by
  let s : Finset (Fin n) := Finset.univ
  have he := subsetSym_action (wires T n) s
    (swap (⟨i,Finset.mem_univ _⟩ : s) ⟨j,Finset.mem_univ _⟩)
  rw [Perm.ofSubtype_swap_eq] at he
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,subsetSym_adjoint (wires_unitary _ _),wires_unitary] at hh
  rw [show (swap i j)⁻¹ = swap i j from rfl] at hh
  have hx := congrArg (fun A => A *ᵥ picked i u v) hh
  rw [← mulVec_mulVec,wires_picked,swap_apply_left] at hx
  exact hx.symm

theorem picked_sym (i : Fin n) (u v : T → ℂ) :
    (n : ℂ) • (subsetSym (wires T n) Finset.univ *ᵥ picked i u v) =
      ∑ j : Fin n, picked j u v := by
  have he := subsetSym_fixed (picked_all (n := n) u v)
  rw [mulVec_sum] at he
  simp_rw [fun j => picked_swap j i u v] at he
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ] at he
  exact he

theorem picked_sym_form (n : ℕ) {u : T → ℂ} (hu : lengthSq u = 1) (v : T → ℂ) :
    ((n+1 : ℕ) : ℂ) • (star (picked (0 : Fin (n+1)) u v) ⬝ᵥ
      subsetSym (wires T (n+1)) Finset.univ *ᵥ picked (0 : Fin (n+1)) u v) =
        (lengthSq v : ℂ) + (n : ℂ) * ((‖star u ⬝ᵥ v‖^2 : ℝ) : ℂ) := by
  rw [← dotProduct_smul,picked_sym,dotProduct_sum,Fin.sum_univ_succ,picked_self _ hu]
  simp_rw [fun i => picked_other (Fin.succ_ne_zero i) hu v]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem picked_ray_form (n : ℕ) (u v w : T → ℂ) :
    star (picked (0 : Fin (n+1)) u v) ⬝ᵥ
      (masked Finset.univ (ray w) *ᵥ picked (0 : Fin (n+1)) u v) =
        ((‖star w ⬝ᵥ u‖^2)^n : ℝ) • (star v ⬝ᵥ (ray w *ᵥ v)) := by
  have h : masked (Finset.univ : Finset (Fin (n+1))) (ray w) = wordPower (n+1) (ray w) := by
    simp only [masked,Finset.mem_univ,ite_true,wordPower]
  rw [h,productKet_ray,ray_form,picked_pure,ray_form,norm_mul,norm_pow,mul_pow,
    ← pow_mul,mul_comm n, pow_mul,mul_comm,Complex.ofReal_mul,Complex.real_smul]

end QuantumSwitch.Accuracy.Optimal.Shared
