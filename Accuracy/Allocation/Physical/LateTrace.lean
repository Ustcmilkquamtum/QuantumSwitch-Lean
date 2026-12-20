import Accuracy.Allocation.Physical.TraceWords

/-! # The late transfer in prefix and suffix coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT Score
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {r u : ℕ} {T : Register}

def tailEmb (r u : ℕ) : Fin u ↪ Fin (r+u) :=
  ⟨Fin.natAdd r,fun _ _ h => by simpa using h⟩

@[simp] theorem tailEmb_apply (r u : ℕ) (i : Fin u) : tailEmb r u i = Fin.natAdd r i := rfl

theorem late_positions (r u : ℕ) :
    (early r u)ᶜ = Finset.univ.map (tailEmb r u) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hn (j : Fin u) : Fin.natAdd r j ≠ Fin.castAdd u i := by
      intro h
      have e := congrArg Fin.val h
      simp at e
      omega
    simp [early,hn]
  · have hn (j : Fin r) : Fin.castAdd u j ≠ Fin.natAdd r i := by
      intro h
      have e := congrArg Fin.val h
      simp at e
      omega
    simp [early,hn]

theorem component_entry (Z : CMatrix (Pair I)) {m : ℕ}
    (i : Fin m) (a b : Pair I) (w v : Words m (Letter I)) :
    component Z 0 1 i (a,w) (b,v) =
      (Fintype.card (Pair I):ℂ)⁻¹ * site 1 (siteMark Z a b) i w v := by
  simp [component,siteMark,Matrix.sum_apply,Matrix.single_apply,ite_mul,ite_and,
    Finset.sum_ite_irrel]

theorem late_entry (Z : CMatrix (Pair I)) (a b : Pair I)
    (x x' : Words r (Letter I)) (y y' : Words u (Letter I)) :
    late r u Z (a,join x y) (b,join x' y') =
      if x = x' then (Fintype.card (Pair I):ℂ)⁻¹ * marks u (siteMark Z a b) y y' else 0 := by
  rw [late,over,late_positions,Finset.sum_map,Matrix.sum_apply]
  simp only [tailEmb_apply,component_entry,site_join,Matrix.one_apply]
  by_cases h : x = x' <;> simp [h,marks,Matrix.sum_apply,Finset.mul_sum]

theorem trace_late (Z : CMatrix (Pair I)) (U V : Opened I T (r+u)) :
    (late r u Z * U * Vᴴ).trace =
      ∑ a : Pair I, ∑ x : Words r (Letter I), ∑ b : Pair I, ∑ l : I,
        (Fintype.card (Pair I):ℂ)⁻¹ * (∑ y : Words u (Letter I), ∑ y' : Words u (Letter I),
          marks u (siteMark Z a b) y y' *
            (∑ z : Fin 2 × T, star (V (a,join x y) (z,l)) * U (b,join x y') (z,l))) := by
  rw [trace_words (r := r) (u := u)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [late_entry,ite_true,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
    conv => rhs; rw [Finset.sum_comm]; arg 2; ext y; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    conv => lhs; arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · intro z _ hz
    simp [late_entry,hz.symm]
  · simp

end QuantumSwitch.Accuracy.Allocation.Physical
