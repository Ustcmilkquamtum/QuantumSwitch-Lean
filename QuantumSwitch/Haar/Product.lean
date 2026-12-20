import QuantumSwitch.Haar.Bivariate
import QuantumSwitch.Haar.Energy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Scalar amplitudes on two independent unitary groups -/

open QIT Matrix MeasureTheory MvPolynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

abbrev Pairs (E : Type) [Fintype E] [DecidableEq E] := Frame E × Frame E
abbrev Cont (E : Type) [Fintype E] [DecidableEq E] := C(Pairs E,ℂ)

variable {E K L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

abbrev law (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] : Measure (Pairs L) :=
  unitaryHaarMeasure.prod unitaryHaarMeasure

abbrev embedL (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] :
    Cont L →L[ℂ] Lp ℂ 2 (law L) := ContinuousMap.toLp 2 (law L) ℂ

def bip (f g : Cont L) : ℂ := ⟪embedL L f, embedL L g⟫_ℂ

theorem bip_def (f g : Cont L) : bip f g =
    ∫ X : Pairs L, conj (f X) * g X ∂law L := by
  rw [bip,embedL,ContinuousMap.inner_toLp]
  simp only [mul_comm]

theorem bip_sq (f : Cont L) :
    bip f f = ((∫ X : Pairs L, ‖f X‖^2 ∂law L : ℝ) : ℂ) := by
  rw [bip_def,← integral_complex_ofReal]
  simp [Complex.conj_mul']

theorem embedL_sq (f : Cont L) :
    ‖embedL L f‖^2 = ∫ X : Pairs L, ‖f X‖^2 ∂law L := by
  have h := bip_sq f
  rw [bip,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa using h

theorem bip_swap (f g : Cont L) : conj (bip f g) = bip g f := inner_conj_symm _ _

theorem bip_cross {f g : Cont L} (u v w z : Func L)
    (hf : ∀ X : Pairs L, f X = u X.1 * v X.2)
    (hg : ∀ X : Pairs L, g X = w X.1 * z X.2) :
    bip f g = pairing u w * pairing v z := by
  rw [bip_def,pairing,pairing,
    ← integral_prod_mul (fun X => conj (u X) * w X) (fun Y => conj (v Y) * z Y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  dsimp only
  rw [hf,hg,map_mul]
  ac_rfl

namespace Model
variable [Fintype E] (M N : Model E K L)

def sample (X : Frame L) : Matrix E K ℂ := fun a i => M.eval X (MvPolynomial.X (a,i))

theorem value_sample (X : Frame L) : value (M.sample X) = M.eval X := by
  apply MvPolynomial.algHom_ext
  rintro ⟨a,i⟩
  rw [value_X]
  rfl

theorem continuous_bvalue (p : BiPoly E K) :
    Continuous (fun X : Pairs L => bvalue (M.sample X.1) (N.sample X.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [bvalue]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul]
    refine hp.mul ?_
    cases x with
    | inl x =>
      simp only [bvalue_left]
      exact (M.regular _).continuous.comp continuous_fst
    | inr y =>
      simp only [bvalue_right]
      exact (N.regular _).continuous.comp continuous_snd

/-- Evaluation as a continuous function of two independent group elements. -/
def two : BiPoly E K →ₐ[ℂ] Cont L where
  toFun p := ⟨fun X => bvalue (M.sample X.1) (N.sample X.2) p, continuous_bvalue M N p⟩
  map_one' := by ext X; exact map_one (bvalue (M.sample X.1) (N.sample X.2))
  map_mul' := by intro p q; ext X; exact map_mul (bvalue (M.sample X.1) (N.sample X.2)) p q
  map_zero' := by ext X; exact map_zero (bvalue (M.sample X.1) (N.sample X.2))
  map_add' := by intro p q; ext X; exact map_add (bvalue (M.sample X.1) (N.sample X.2)) p q
  commutes' := by intro c; ext X; exact (bvalue (M.sample X.1) (N.sample X.2)).commutes c

theorem two_apply (p : BiPoly E K) (X : Pairs L) :
    M.two N p X = bvalue (M.sample X.1) (N.sample X.2) p := rfl

theorem two_tensor (f g : Poly E K) (X : Pairs L) :
    M.two N (pureTensor f g) X = M.eval X.1 f * N.eval X.2 g := by
  rw [two_apply,bvalue_tensor,value_sample,value_sample]

theorem two_ip (p q r s : Poly E K) :
    bip (M.two N (pureTensor p q)) (M.two N (pureTensor r s)) = M.ip p r * N.ip q s :=
  bip_cross (fun X => M.eval X p) (fun X => N.eval X q)
    (fun X => M.eval X r) (fun X => N.eval X s) (two_tensor _ _ _ _) (two_tensor _ _ _ _)

end Model
end QuantumSwitch.Haar
