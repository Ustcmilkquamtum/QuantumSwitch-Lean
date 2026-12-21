import Accuracy.Optimal.Moments.Rotate
import Accuracy.Optimal.Moments.Lamp
import Accuracy.Optimal.Moments.DiffPowers
import Accuracy.Optimal.Moments.InsertMean

/-! # Matrix moments with arbitrary left and right powers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k p d : ℕ}
  {ℓ a b t : ℝ}

variable {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}

variable (C : Couple k H) (c e : Bit) (m n : ℕ)
  (M : CMatrix (Data k) → CMatrix H) (E : CMatrix (Data k) → CMatrix X)

def dressed (K : CMatrix (Data k)) : CMatrix H :=
  (C.side false).lamp e c K ^m * ((C.side false).lamp c e K ^n * M K)

def rawMoment (K : CMatrix (Data k)) : CMatrix (X × H) :=
  E K ⊗ₖ dressed C c e m n M K

def moment := MeanK (rawMoment C c e m n M E)

variable {C M E} {l : ℕ}

theorem poly_dressed (h : PolyK M) :
    PolyK (dressed C c e m n M) :=
  (((C.side false).lamp_poly _ _).pow _).mul ((((C.side false).lamp_poly _ _).pow _).mul h)

theorem poly_raw (he : PolyK E) (h : PolyK M) : PolyK (rawMoment C c e m n M E) :=
  he.kron (poly_dressed _ _ _ _ h)

theorem dressed_adjoint (h : SymbolLaw C M) (x : Sample k) :
    (dressed C c e m n M (collectiveK x))ᴴ = dressed C c e n m M (collectiveK x) := by
  simp only [dressed,Matrix.conjTranspose_mul,Matrix.conjTranspose_pow,WordAct.lamp_adj,h.adj,
    ((h.lamp _ _ _).pow_right _).eq,Matrix.mul_assoc]

theorem moment_adjoint (h : SymbolLaw C M) (he : Decoration c l E) :
    (moment C c e m n M E)ᴴ = moment C c e n m M E := by
  rw [moment,MeanK,← meanMat_adjoint]
  congr 1
  funext x
  simp only [Function.comp_apply,rawMoment,Matrix.conjTranspose_kronecker,he.adj,
    dressed_adjoint c e m n h]

theorem moment_zero (he : Priced C hl c₀ l M E) :
    Product (C.alphabet hl) (X := X) (Y := X) l (insertPrice k ℓ ^l)
      (moment C c₀ e 0 0 M E) := by
  have hr : rawMoment C c₀ e 0 0 M E = combined E M := by
    funext K
    simp [rawMoment,dressed,combined]
  rw [moment,hr]
  exact he.price

theorem raw_succ (h : SymbolLaw C M) (K : CMatrix (Data k)) :
    rawMoment C c e m (n+1) M E K =
      ∑ i, ∑ j, (K (e,j) (c,i) • rawMoment C c e m n M E K) *
        liftOp X ((C.side false).unit (c,i) (e,j)) := by
  have he : rawMoment C c e m (n+1) M E K =
      rawMoment C c e m n M E K * liftOp X ((C.side false).lamp c e K) := by
    rw [rawMoment,rawMoment,liftOp,← Matrix.mul_kronecker_mul,Matrix.mul_one,dressed,dressed,
      pow_succ,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,(h.lamp c e K).eq]
  rw [he]
  conv_lhs => arg 2; rw [WordAct.lamp]
  simp only [lift_sum,lift_scale,Matrix.mul_sum,Matrix.mul_smul,
    Matrix.smul_mul]

end QuantumSwitch.Accuracy.Optimal.Moments
