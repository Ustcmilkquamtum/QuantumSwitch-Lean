import Accuracy.Score.Polar.Scale
import Accuracy.Score.Wirtinger.LocalInverse

/-! # The open cone of positive definite Hermitian matrices -/

open Matrix QIT MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def cone (I : Type) [Fintype I] [DecidableEq I] : Set (Herm I) :=
  {C | C.val.PosDef}

theorem mem_cone_iff {C : Herm I} :
    C ∈ cone I ↔ ∃ K : CMatrix I, IsUnit K ∧ gram K = C := by
  change C.val.PosDef ↔ _
  rw [← Matrix.isStrictlyPositive_iff_posDef,
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self]
  exact exists_congr fun K => and_congr_right fun _ => by
    rw [Subtype.ext_iff]
    exact eq_comm

theorem gram_mem {K : CMatrix I} (hK : IsUnit K) : gram K ∈ cone I :=
  mem_cone_iff.mpr ⟨K,hK,rfl⟩

theorem one_mem : (1 : Herm I) ∈ cone I :=
  mem_cone_iff.mpr ⟨1,isUnit_one,Subtype.ext (by simp [gram])⟩

theorem continuous_congruence (I : Type) [Fintype I] [DecidableEq I] :
    Continuous (fun x : CMatrix I × Herm I => congruence x.1 x.2) :=
  Continuous.subtype_mk
    ((continuous_fst.matrix_conjTranspose.mul (continuous_subtype_val.comp continuous_snd)).mul
      continuous_fst) _

theorem congruence_unit {K : CMatrix I} {C : Herm I} (h : congruence K C ∈ cone I) :
    IsUnit K := by
  have hh := ((Matrix.isUnit_iff_isUnit_det _).mp (show (Kᴴ * C.val * K).PosDef from h).isUnit)
  rw [Matrix.isUnit_iff_isUnit_det]
  rw [Matrix.det_mul] at hh
  exact isUnit_of_mul_isUnit_right hh

theorem open_units (I : Type) [Fintype I] [DecidableEq I] :
    IsOpen {K : CMatrix I | IsUnit K} := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne_fun continuous_id.matrix_det continuous_const

theorem cone_open (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    IsOpen (cone I) := by
  rw [isOpen_iff_mem_nhds]
  intro C hc
  obtain ⟨K,hK,rfl⟩ := mem_cone_iff.mp hc
  obtain ⟨s, hs, he, h⟩ := Wirtinger.smooth_section hK
  have hu : ∀ᶠ Y in 𝓝 (Wirtinger.gram K), IsUnit (s Y) :=
    hs.continuousAt.eventually ((open_units I).eventually_mem (show IsUnit (s _) by rwa [he]))
  have ht : Tendsto (fun D : Herm I => D.val) (𝓝 (gram K)) (𝓝 (Wirtinger.gram K)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually hu, ht.eventually h] with D hd hy
  exact mem_cone_iff.mpr ⟨_,hd,Subtype.ext (hy D.property)⟩

theorem congruence_gram (A B : CMatrix I) : congruence A (gram B) = gram (B * A) := by
  apply Subtype.ext
  simp only [congruence, gram, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem congruence_one (C : Herm I) : congruence 1 C = C := by
  apply Subtype.ext
  change (1 : CMatrix I)ᴴ * C.val * 1 = _
  simp

theorem congruence_mul (A B : CMatrix I) (C : Herm I) :
    congruence (A * B) C = congruence B (congruence A C) := by
  apply Subtype.ext
  change (A * B)ᴴ * C.val * (A * B) = Bᴴ * (Aᴴ * C.val * A) * B
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem measurable_inv (I : Type) [Fintype I] [DecidableEq I] :
    Measurable (fun K : CMatrix I => K⁻¹) := by
  change Measurable (fun K : CMatrix I => Ring.inverse K.det • K.adjugate)
  simp_rw [Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem measurable_J (I : Type) [Fintype I] [DecidableEq I] :
    Measurable (J (I := I)) :=
  ((continuous_id.matrix_det.norm.pow _).measurable).ennreal_ofReal

theorem measurable_D (I : Type) [Fintype I] [DecidableEq I] :
    Measurable (D (I := I)) :=
  ((continuous_subtype_val.matrix_det.norm.pow _).measurable).ennreal_ofReal

end QuantumSwitch.Accuracy.Score.Polar
