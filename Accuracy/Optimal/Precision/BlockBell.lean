import Accuracy.Optimal.Precision.InsertionPrice
import Accuracy.Optimal.Precision.BellReadout
import Accuracy.Optimal.Shared.Damping

/-! # A deterministic Bell bound on any block of B positions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared Shared.ColumnSite
open scoped MatrixOrder ComplexOrder

theorem Readout.rays_bound {X : Register} (J : Readout k X) :
    J.rays ≤ 1 := by
  have hi (j : J.labels) : ray (J.dir j) ≤ (1 : CMatrix (Fin k)) :=
    ray_le_one (show Gaussian.lengthSq (J.dir j) ≤ 1 from (J.unit j).le)
  have hl (j : J.labels) :
      ray (J.dir j) ⊗ₖ ((J.K j)ᴴ * J.K j) ≤
        (1 : CMatrix (Fin k)) ⊗ₖ ((J.K j)ᴴ * J.K j) := by
    apply Matrix.le_iff.mpr
    convert (Matrix.le_iff.mp (hi j)).kronecker (Matrix.posSemidef_conjTranspose_mul_self (J.K j)) using 1
    ext i r
    simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hl j)).trans ?_
  have he : (∑ j, (1 : CMatrix (Fin k)) ⊗ₖ ((J.K j)ᴴ * J.K j)) =
      (1 : CMatrix (Fin k)) ⊗ₖ (∑ j, (J.K j)ᴴ * J.K j) := by
    ext i r
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  rw [he,← Matrix.one_kronecker_one,Matrix.le_iff]
  convert (Matrix.PosSemidef.one : (1 : CMatrix (Fin k)).PosSemidef).kronecker (Matrix.le_iff.mp J.total) using 1
  ext i r
  simp only [Matrix.sub_apply,Matrix.kroneckerMap_apply,mul_sub]

open Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem addTape_id : S.addTape C a 1 = 1 := by
  have hi : Injective (S.arrange C a) := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    simp only [arrange,Prod.mk.injEq] at h
    exact Prod.ext h.1 ((S.dropTape C a).injective (Prod.ext h.2.2 h.2.1))
  ext x y
  simp [addTape,join3_one,Matrix.one_apply,hi.eq_iff]

theorem block_bell : S.BlockBell C a := by
  intro I v
  obtain ⟨J,hJ⟩ := Blank.measure (S.showB C a) 0 I
  have ha := hJ.trans (smul_le_smul_of_nonneg_left J.rays_bound (by positivity))
  have hh := energy_mono (S.addTape_mono C a ha) (uncurry v)
  rw [S.bill_Bline,S.addTape_scale,energy_scalar,S.addTape_id,energy_one,weight_prod] at hh
  exact hh

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
