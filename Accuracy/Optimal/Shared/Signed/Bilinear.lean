import Accuracy.Optimal.Shared.Signed.Fee

/-! # Real bilinearity of a marked readout in the two chosen directions -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

variable {k : ℕ} (q : ℕ) (c d : Bit)

def slot (c : Bit) (i : Fin k) : Vec (Fin k) →ₗ[ℝ] (Release k → ℂ) where
  toFun u r := match r with
    | none => 0
    | some (b,x,j) => if (b,j) = (c,i) then u x else 0
  map_add' := by
    intro u v
    funext r
    rcases r with _ | ⟨b,x,j⟩
    · simp
    by_cases h : (b,j) = (c,i) <;> simp [h,-Prod.mk.injEq]
  map_smul' := by
    intro a v
    funext r
    rcases r with _ | ⟨b,x,j⟩
    · simp
    by_cases h : (b,j) = (c,i) <;> simp [h,-Prod.mk.injEq]

theorem slot_eq (a : Axes k) (i : Fin k) (z : Release k) :
    slot c i (WithLp.toLp 2 (a.dir c)) z = a.embed z (c,i) := by
  rcases z with _ | ⟨b,x,j⟩
  · rfl
  by_cases h : b = c
  · subst b
    rfl
  simp [slot,h]

def bilinear : Vec (Fin k) →ₗ[ℝ] Vec (Fin k) →ₗ[ℝ] CMatrix (Tape k q × Fin k) where
  toFun u := {
    toFun w := (k:ℝ)⁻¹ • ∑ i, ∑ j,
      (homogeneous (Release k) q).gen (vecMulVec (slot c i u) (star (slot d j w))) ⊗ₖ
        Matrix.single i j (1 : ℂ)
    map_add' := by
      intro w z
      simp only [map_add,star_add,vecMulVec_add,Matrix.add_kronecker,Finset.sum_add_distrib,
        smul_add]
    map_smul' := by
      intro r w
      simp only [map_smul,star_smul,star_trivial,vecMulVec_smul,
        (homogeneous (Release k) q).gen.map_smul_of_tower,
        Matrix.smul_kronecker,← Finset.smul_sum,RingHom.id_apply]
      rw [smul_comm] }
  map_add' := by
    intro v u
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,
      add_vecMulVec,Matrix.add_kronecker,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro r v
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,
      smul_vecMulVec,(homogeneous (Release k) q).gen.map_smul_of_tower,
      Matrix.smul_kronecker,← Finset.smul_sum,RingHom.id_apply]
    rw [smul_comm]

theorem bilinear_eq (a : Axes k) :
    bilinear q c d (WithLp.toLp 2 (a.dir c)) (WithLp.toLp 2 (a.dir d)) =
      signedMark q a c d := by
  have he (i j : Fin k) : vecMulVec (slot c i (WithLp.toLp 2 (a.dir c)))
      (star (slot d j (WithLp.toLp 2 (a.dir d)))) = a.unitOp (c,i) (d,j) := by
    ext x y
    rw [vecMulVec_apply,Pi.star_apply,slot_eq,slot_eq,Axes.unitOp_entry]
    rfl
  simp only [bilinear,LinearMap.coe_mk,AddHom.coe_mk,he,signedMark,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.coe_smul]
  rfl

theorem bilinear_net {s : Finset (Vec (Fin k))} (hs : TestNet s) {c d : Bit}
    (h : c ≠ d) (v w : s) :
    bilinear q c d v w = signedMark q (axes hs c (v,w)) c d := by
  rw [← bilinear_eq]
  simp only [axes,Panel.axes,ite_true,ite_eq_right (Ne.symm h),WithLp.toLp_ofLp]

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
