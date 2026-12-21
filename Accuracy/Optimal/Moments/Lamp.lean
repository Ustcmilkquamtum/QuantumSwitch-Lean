import Accuracy.Optimal.Moments.Paired
import Accuracy.Optimal.Moments.GramFlow
import Accuracy.Optimal.Moments.SymbolLaw

/-! # The off-diagonal multiplication operator and its active derivative -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

namespace WordAct

variable (R : WordAct (Data k) H)

def lamp (c e : Bit) (K : CMatrix (Data k)) : CMatrix H :=
  ∑ i, ∑ j, K (e,j) (c,i) • R.unit (c,i) (e,j)

def glint (c e : Bit) (K : CMatrix (Data k)) (i j : Fin k) : CMatrix H :=
  ∑ b, K (c,b) (c,i) • R.unit (e,j) (c,b)

theorem lamp_poly (c e : Bit) : PolyK (R.lamp c e) :=
  PolyK.sum fun _ => PolyK.sum fun _ => (PolyK.const _).smul (Algebraic.entry _ _)

theorem glint_poly (c e : Bit) (i j : Fin k) : PolyK (fun K => R.glint c e K i j) :=
  PolyK.sum fun _ => (PolyK.const _).smul (Algebraic.entry _ _)

theorem lamp_adj (c e : Bit) (x : Sample k) :
    (R.lamp c e (collectiveK x))ᴴ = R.lamp e c (collectiveK x) := by
  have h : (collectiveK x)ᴴ = collectiveK x :=
    (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.eq
  have hx (a b : Data k) : star (collectiveK x a b) = collectiveK x b a :=
    congrArg (fun K => K b a) h
  rw [lamp,lamp,Finset.sum_comm]
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,unit_adj,hx]

theorem lamp_comm (h : c₀ ≠ e₀) (K : CMatrix (Data k)) (i j : Fin k) :
    Commute (R.lamp c₀ e₀ K) (R.unit (c₀,i) (e₀,j)) := by
  have hv (a b : Fin k) : Commute (R.unit (c₀,a) (e₀,b)) (R.unit (c₀,i) (e₀,j)) := by
    apply sub_eq_zero.mp
    simp [unit_lie,h.symm]
  unfold Commute SemiconjBy lamp
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,(hv _ _).eq]

theorem glint_comm (h : c₀ ≠ e₀) (K : CMatrix (Data k)) (i j : Fin k) :
    Commute (R.glint c₀ e₀ K i j) (R.lamp e₀ c₀ K) := by
  unfold Commute SemiconjBy glint
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    (R.lamp_comm h.symm K _ _).eq]

theorem lamp_active (c e : Bit) (K : CMatrix (Data k)) (i j : Fin k) :
    Tangent (fun z => R.lamp e c (flowAt (c,i) (e,j) K z)) (R.glint c e K i j) := by
  have hv := Tangent.sum Finset.univ fun a => Tangent.sum Finset.univ fun b =>
    Tangent.times (flow_entry K (c,i) (e,j) (c,b) (e,a)) (R.unit (e,a) (c,b))
  simpa [ite_smul,lamp,glint] using hv

theorem lamp_flat (h : c₀ ≠ e₀) (K : CMatrix (Data k)) (i j : Fin k) :
    Tangent (fun z => R.lamp c₀ e₀ (flowAt (c₀,i) (e₀,j) K z)) 0 := by
  have hv := Tangent.sum Finset.univ fun a => Tangent.sum Finset.univ fun b =>
    Tangent.times (flow_entry K (c₀,i) (e₀,j) (e₀,b) (c₀,a)) (R.unit (c₀,a) (e₀,b))
  simpa [h,lamp] using hv

end WordAct

theorem SymbolLaw.lamp (h : SymbolLaw C M) (c e : Bit) (K : CMatrix (Data k)) :
    Commute (M K) ((C.side false).lamp c e K) := by
  unfold Commute SemiconjBy WordAct.lamp
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,(h.comm K _ _).eq]

end QuantumSwitch.Accuracy.Optimal.Moments
