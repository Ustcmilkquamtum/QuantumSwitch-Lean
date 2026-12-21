import Accuracy.Optimal.Precision.LocalBound

/-!
# Bounding the input term at a coincident B insertion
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

open Moments World

namespace LocalBound

theorem trace_ratio [NeZero k] {Q : CMatrix (Fin k)} (hq : (k:ℝ)/2 ≤ Q.trace.re) :
    ‖traceRatio Q‖ ≤ 4 := by
  have ht : (0:ℝ) < ‖Q.trace‖ := by
    have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
    linarith [Complex.re_le_norm Q.trace]
  rw [traceRatio,norm_pow,norm_div,Complex.norm_natCast]
  have hd : (k:ℝ) / ‖Q.trace‖ ≤ 2 :=
    (div_le_iff₀ ht).mpr (by linarith [Complex.re_le_norm Q.trace])
  nlinarith [div_nonneg (Nat.cast_nonneg k) ht.le]

theorem sector (a : Tag K) (b c e : Bit) {D : CMatrix (Fin k)} (h : Bound 1 D) :
    Bound 1 (boost b c e (fun i => if i = a then D else 0)) := by
  let U (d : Bit) := BasisMap.send (fun x : Fin k => (a,b,d,x))
  have hi (d : Bit) : (U d)ᴴ * U d = 1 := BasisMap.iso
    (fun x y he => congrArg (fun u : Code k K => u.2.2.2) he)
  have he : boost b c e (fun i => if i = a then D else 0) = U c * D * (U e)ᴴ := by
    ext ⟨u,r,x,i⟩ ⟨v,s,y,j⟩
    simp [boost,atGroup,U,BasisMap.send,Matrix.mul_apply,ite_and,ite_mul,mul_ite,
      Finset.sum_ite_irrel,apply_ite star]
    by_cases hu : u = a <;> by_cases hv : v = a <;>
      simp [hu,hv,Ne.symm,ite_and]
    all_goals grind
  rw [he]
  exact place (hi _) (hi _) (by norm_num) h

variable [NeZero k] [NeZero K]

theorem reset (A : CMatrix (Code k K)) :
    resetLaw A = (Iso.expose retract)ᴴ * ((1 : CMatrix (Reset k K)) ⊗ₖ A) *
      Iso.expose retract := by
  ext x y
  simp only [resetLaw,LinearMap.coe_mk,AddHom.coe_mk,Iso.expose,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type (α₁ := Reset k K) (α₂ := Code k K)]
  simp [Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem reset_bound {A : CMatrix (Code k K)} {d : ℝ} (hd : 0 ≤ d) (h : Bound d A) :
    Bound d (resetLaw A) := by
  rw [reset]
  exact restrain (Iso.expose_iso (retract_iso _ _)) (Iso.expose_iso (retract_iso _ _))
    hd h.tensor_left

theorem stage (Q : CMatrix (Fin k)) (h : IsStarProjection Q) (b : Tag K)
    (c e : Bit) (g : Pair k) : Bound 1 (firstStage Q c e g b) := by
  have hp : Bound 1 Q := Bound.projection Q h.isSelfAdjoint h.isIdempotentElem.eq
  apply reset_bound (by norm_num)
  apply sector
  simpa using hp.comp ((unitEntry_bound g).comp hp (by norm_num)) (by norm_num)

end LocalBound

namespace Round

variable {X Y : Register} (P : Round (Device k K) X Y)

theorem relay_bound {D : CMatrix (Port k K)} {a : ℝ} (ha : 0 ≤ a) (h : Bound a D) :
    Bound a (P.relay D) :=
  LocalBound.restrain P.isoV P.isoV ha h.tensor_right

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
