import Accuracy.Lower.Frame.Packed

/-!
# Tensor products on the retained history

The map below acts only on the private coordinate of each call.
Composition and taking adjoints are pointwise in the slots, and
inserting a single record operator changes just that factor.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped ComplexConjugate

variable {E : Type} [Fintype E] {k n : ℕ} {C : Protocol k n}

def kernel (M : Fin n → CMatrix E) : CMatrix (Fin n → E) :=
  Matrix.of fun h g => ∏ t, M t (h t) (g t)

theorem kernel_comp (M N : Fin n → CMatrix E) :
    kernel M * kernel N = kernel (fun t => M t * N t) := by
  ext h g
  simp only [kernel, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => E)
    (fun t e => M t (h t) e * N t e (g t))).symm

omit [Fintype E] in
theorem kernel_adjoint (M : Fin n → CMatrix E) :
    (kernel M)ᴴ = kernel (fun t => (M t)ᴴ) := by
  ext h g
  simp [kernel]

omit [Fintype E] in
theorem kernel_one [DecidableEq E] :
    kernel (fun _ : Fin n => (1 : CMatrix E)) = 1 := by
  ext h g
  simp [kernel, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

theorem kernel_record (M : Fin n → CMatrix E) (s : Fin n) (D : CMatrix E) (h g : Fin n → E) :
    ∑ e, D (h s) e * kernel M (update h s e) g =
      kernel (update M s (D * M s)) h g := by
  simp only [kernel, Matrix.of_apply]
  conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self,
    Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1,
    update_of_ne (Finset.mem_erase.mp ht).1]

abbrev PrivateFactors (k n : ℕ) := Fin n → CMatrix (Private k)

def act (C : Protocol k n) (M : PrivateFactors k n) : State C →ₗ[ℂ] State C where
  toFun v z := ∑ g, kernel M z.2.1 g * v (z.1,g,z.2.2)
  map_add' u v := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by funext z; simp [Finset.mul_sum,mul_left_comm]

theorem act_apply (M : PrivateFactors k n) (v : State C) (r : Fin k)
    (h : Fin n → Private k) (y : C.env × Visible k) :
    act C M v (r,h,y) = ∑ g, kernel M h g * v (r,g,y) := rfl

theorem act_comp (M N : PrivateFactors k n) (v : State C) :
    act C M (act C N v) = act C (fun t => M t * N t) v := by
  funext ⟨r,h,y⟩
  change (kernel M *ᵥ (kernel N *ᵥ fun g => v (r,g,y))) h =
    (kernel (fun t => M t * N t) *ᵥ fun g => v (r,g,y)) h
  rw [Matrix.mulVec_mulVec, kernel_comp]

theorem act_adjoint (M : PrivateFactors k n) (u v : State C) :
    overlap (act C M u) v = overlap u (act C (fun t => (M t)ᴴ) v) := by
  rw [overlap,overlap,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  change overlap (kernel M *ᵥ fun h => u (r,h,y)) (fun h => v (r,h,y)) =
    overlap (fun h => u (r,h,y)) (kernel (fun t => (M t)ᴴ) *ᵥ fun h => v (r,h,y))
  rw [← kernel_adjoint, adjoint_pair, Matrix.conjTranspose_conjTranspose]

theorem act_record (M : PrivateFactors k n) (s : Fin n) (D : CMatrix (Private k))
    (v : State C) :
    recordOp C (Fin k) s D (act C M v) = act C (update M s (D * M s)) v := by
  funext ⟨r,h,y⟩
  rw [recordOp_apply,act_apply]
  have he (e : Private k) := act_apply (C := C) M v r (update h s e) y
  simp only [he, ← kernel_record, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem act_out (M : PrivateFactors k n) (D : CMatrix (Visible k)) (v : State C) :
    outMap C (Private k) (Fin k) D (act C M v) =
      act C M (outMap C (Private k) (Fin k) D v) := by
  funext ⟨r,h,a,y⟩
  simp only [outMap, act, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem act_ref (M : PrivateFactors k n) (D : CMatrix (Fin k)) (v : State C) :
    refMap C (Private k) D (act C M v) = act C M (refMap C (Private k) D v) := by
  funext ⟨r,h,a,y⟩
  simp only [refMap, act, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QuantumSwitch.Accuracy.Lower.Frame
