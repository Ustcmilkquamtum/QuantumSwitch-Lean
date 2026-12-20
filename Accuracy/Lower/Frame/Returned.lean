import Accuracy.Lower.Frame.Visible
import Accuracy.Lower.Frame.OrderedAdjoint

/-!
# Returned data and interchange with the reference

The two compressed endpoint registers have the same dimension. The
swap is an involutive isometry on the full ambient space, and commutes
with all marks on private records.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k n : ℕ} {C : Protocol k n}

def returned (D : CMatrix (Fin k)) : CMatrix (Visible k) :=
  Matrix.of fun y x =>
    if y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.1 = x.2.2.1 then D y.2.2.2 x.2.2.2 else 0

def part (P : CMatrix (Pair k)) (l : Pair k) : CMatrix (Fin k) :=
  Matrix.of fun i j => P (i,j) l

def endOut (C : Protocol k n) (D : CMatrix (Fin k)) : State C →ₗ[ℂ] State C :=
  outMap C (Private k) (Fin k) (returned D)

def exchange (C : Protocol k n) : State C →ₗ[ℂ] State C where
  toFun v z :=
    v (z.2.2.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem endOut_apply (D : CMatrix (Fin k)) (v : State C) (r : Fin k)
    (h : Fin n → Private k) (a : C.env) (b : Bit) (t : Fin 3) (c : Bit) (i : Fin k) :
    endOut C D v (r,h,a,b,t,c,i) =
      ∑ j, D i j * v (r,h,a,b,t,c,j) := by
  change ∑ x : Visible k, returned D (b,t,c,i) x * v (r,h,a,x) = _
  simp [returned, Fintype.sum_prod_type, ite_and, ite_mul]

theorem returned_adjoint (D : CMatrix (Fin k)) :
    (returned D)ᴴ = returned Dᴴ := by
  ext y x
  simp [returned, apply_ite (starRingEnd ℂ), eq_comm]

theorem part_adjoint (P : CMatrix (Pair k)) (l : Pair k) :
    (part P l)ᴴ = part (turn P) l.swap := by
  ext i j
  simp [part, turn]

theorem endOut_adjoint (D : CMatrix (Fin k)) (u v : State C) :
    overlap u (endOut C D v) = overlap (endOut C Dᴴ u) v := by
  rw [endOut, outMap_pair, returned_adjoint]
  rfl

theorem exchange_apply (v : State C) (r : Fin k)
    (h : Fin n → Private k) (a : C.env) (b : Bit) (t : Fin 3) (c : Bit) (i : Fin k) :
    exchange C v (r,h,a,b,t,c,i) = v (i,h,a,b,t,c,r) := rfl

@[simp] theorem exchange_exchange (v : State C) : exchange C (exchange C v) = v := rfl

theorem exchange_pair (u v : State C) :
    overlap (exchange C u) (exchange C v) = overlap u v := by
  let f : Space C (Private k) (Fin k) ≃ Space C (Private k) (Fin k) :=
    { toFun := fun z =>
        (z.2.2.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.1)
      invFun := fun z =>
        (z.2.2.2.2.2.2,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact f.sum_comp (fun z => conj (u z) * v z)

theorem exchange_weight (u : State C) :
    weight (exchange C u) = weight u := by
  apply Complex.ofReal_injective
  rw [← overlap_self, ← overlap_self, exchange_pair]

theorem exchange_endOut (D : CMatrix (Fin k)) (v : State C) :
    exchange C (endOut C D v) = refMap C (Private k) D (exchange C v) := by
  funext ⟨r,h,a,b,t,c,i⟩
  rw [exchange_apply, endOut_apply, ref_apply]
  rfl

theorem exchange_ref (D : CMatrix (Fin k)) (v : State C) :
    exchange C (refMap C (Private k) D v) = endOut C D (exchange C v) := by
  rw [← exchange_exchange v, ← exchange_endOut D (exchange C v), exchange_exchange,
    exchange_exchange]

theorem exchange_record (s : Fin n) (M : CMatrix (Private k)) (v : State C) :
    exchange C (recordOp C (Fin k) s M v) = recordOp C (Fin k) s M (exchange C v) := by
  funext ⟨r,h,a,b,t,c,i⟩
  rw [exchange_apply, recordOp_apply, recordOp_apply]
  rfl

theorem endOut_ref (D M : CMatrix (Fin k)) (v : State C) :
    endOut C D (refMap C (Private k) M v) = refMap C (Private k) M (endOut C D v) :=
  outMap_ref (C := C) (returned D) M v

theorem endOut_record (D : CMatrix (Fin k)) (s : Fin n) (M : CMatrix (Private k)) (v : State C) :
    endOut C D (recordOp C (Fin k) s M v) = recordOp C (Fin k) s M (endOut C D v) :=
  outMap_touch (C := C) (returned D) s ((1 : CMatrix (Fin k)) ⊗ₖ M) v

theorem ref_record (D : CMatrix (Fin k)) (s : Fin n) (M : CMatrix (Private k)) (v : State C) :
    refMap C (Private k) D (recordOp C (Fin k) s M v) =
      recordOp C (Fin k) s M (refMap C (Private k) D v) := by
  funext ⟨r,h,y⟩
  rw [ref_apply, recordOp_apply]
  have he (i : Fin k) := recordOp_apply (C := C) s M v i h y
  have hf (e : Private k) := ref_apply (C := C) D v r (Function.update h s e,y)
  simp only [he, hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

end QuantumSwitch.Accuracy.Lower.Frame
