import Accuracy.Lower.Frame.Signal

/-!
# The derivative and a transfer at the same occurrence

The inner decoder cancels the emitted record. Against the original
query the outer decoder cancels as well. The remaining matrix unit
is on the incoming target, with coefficient given by a diagonal
entry of the horizontal projection.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k : ℕ}

namespace Geometry

theorem signal_left (G : Geometry k) (c d : Bit) (p l : Pair k) (u : Target k)
    (i y j : Fin k) :
    overlap (G.record u i) (G.signal c d p (unitEntry l) *ᵥ left (G.recVec d y j)) =
      overlap (G.decode c *ᵥ G.record u i)
        (fun r => if p = (r.1,y) ∧ l = (r.2,j) then 1 else 0) := by
  rw [signal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjoint_pair (G.decode c)ᴴ,
    Matrix.conjTranspose_conjTranspose]
  apply congrArg (overlap _)
  funext r
  unfold Matrix.mulVec
  change (∑ x, rawSignal p (unitEntry l) r x *
    (G.decode d *ᵥ left (G.recVec d y j)) x) = _
  simp [decode_left, rawSignal, unitEntry, ite_and]

theorem signal_slope (G : Geometry k) (V : Basis k) (c d : Bit)
    (p l r : Pair k) (e : Private k) (y v : Target k) :
    changeRecord (T := Wire k) (G.signal c d p (unitEntry l)) (G.slope V c d r) e y v =
      if v.1 = 1 ∧ d = v.2.1 then
        bell k * (out V c r.1 y * (G.signal c d p (unitEntry l) *ᵥ
          left (G.recVec d v.2.2 r.2)) e) else 0 := by
  by_cases h : v.1 = 1 ∧ d = v.2.1 <;>
    simp [changeRecord, slope, h, Matrix.sum_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_left_comm, mul_add]

theorem slope_mark (G : Geometry k) (V : Basis k) (c d : Bit)
    (p l r : Pair k) (u v : Target k) :
    (∑ e, ∑ y, conj (G.kraus V e y u) *
      changeRecord (T := Wire k) (G.signal c d p (unitEntry l)) (G.slope V c d r) e y v) =
      if r = l ∧ u = (1,c,p.1) ∧ v = (1,d,p.2) then (k : ℂ)⁻¹ else 0 := by
  simp only [signal_slope]
  by_cases hv : v.1 = 1 ∧ d = v.2.1
  · simp only [ite_eq_left hv, kraus, Matrix.of_apply]
    rw [simple_pair (bell k) (display V u) (out V c r.1) (G.record u)
      (G.signal c d p (unitEntry l) *ᵥ left (G.recVec d v.2.2 r.2)) r.1,
      conj_bell, bell_sq]
    simp_rw [G.signal_left]
    rcases u with ⟨s,a,x⟩
    rcases v with ⟨t,b,y⟩
    obtain ⟨rfl,rfl⟩ : t = 1 ∧ d = b := hv
    fin_cases s <;> simp [display]
    by_cases ha : a = c
    · subst a
      simp only [record]
      simp [decode_left, overlap, Fintype.sum_prod_type, ite_and, Prod.ext_iff]
      split_ifs <;> simp_all
    · simp [ha]
  · have hne : v ≠ (1,d,p.2) := fun e => hv (by rw [e]; simp)
    simp [hv, hne]

theorem slope_mark_gram (G : Geometry k) (V : Basis k) (c d : Bit) (p l r : Pair k) :
    innerStep (T := Wire k) (G.kraus V)
      (changeRecord (G.signal c d p (unitEntry l)) (G.slope V c d r)) =
      if r = l then (k : ℂ)⁻¹ • Matrix.single (1,c,p.1) (1,d,p.2) 1 else 0 := by
  ext u v
  simp only [innerStep, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, slope_mark]
  by_cases h : r = l <;> simp [h, Matrix.single_apply, eq_comm]

theorem vary_mark_gram (G : Geometry k) (V : Basis k) (c d : Bit)
    (P : CMatrix (Pair k)) (p l : Pair k) :
    innerStep (T := Wire k) (G.kraus V)
      (changeRecord (G.signal c d p (unitEntry l)) (G.vary V c d P l)) =
      (P l l * (k : ℂ)⁻¹) • Matrix.single (1,c,p.1) (1,d,p.2) 1 := by
  have he (e : Private k) :
      changeRecord (T := Wire k) (G.signal c d p (unitEntry l)) (G.vary V c d P l) e =
        ∑ r, P r l • changeRecord (T := Wire k) (G.signal c d p (unitEntry l))
          (G.slope V c d r) e := by
    simp only [changeRecord, vary, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]
  simp only [innerStep, he, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  change ∑ r, P r l • innerStep (T := Wire k) (G.kraus V)
    (changeRecord (G.signal c d p (unitEntry l)) (G.slope V c d r)) = _
  simp [slope_mark_gram, smul_ite]

end Geometry
end QuantumSwitch.Accuracy.Lower.Frame
