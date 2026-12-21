import Accuracy.Optimal.Sectors.Beam

/-! # Joint B-frame and A-record estimates at all completed rounds -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K R : ℕ} [NeZero k] [NeZero K] {E : Register}

variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

open Second

theorem calibrated_B (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (h : J.HasBudget G d A) (i : Fin (q+1)) :
    Calibrated (beam J D d v G O F i) A (load q k) := by
  have ha₁ : 1 ≤ A := by linarith only [ha]
  have ha' := zero_lt_one.trans_le ha₁
  have ht' := zero_lt_one.trans_le hT
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hc := pair_controlled J D d v G O F hv h true
  refine ⟨ha,hT,beam_poly J D d v G O F i,?_,?_,?_,?_,?_⟩
  · intro V
    rw [beam_basis]
    exact norm_pair J D d v G O F hv true V i
  · intro u V t ht hb
    rw [beam_basis]
    exact hc.count u V (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) hb i
  · intro u V g hg
    rw [beam_basis]
    exact record_bound ha₁ hT hc u V i hg
  · intro V g hg
    refine (beam_bound J D d v G O F hv (by positivity : 0 ≤ (11/load q k)*(A/k))
      (box_test F V ha₁ hT hg) i).trans_eq ?_
    congr 1
    calc
      _ = (11/load q k)*(A/k)*((k:ℝ)^2*load q k) := by rw [load_id]
      _ = _ := by unfold exponent; field_simp
  intro V w hw
  refine (beam_bound J D d v G O F hv (by positivity : 0 ≤ 12*(A/k))
    (box_ray F V ha₁ hw) i).trans_eq ?_
  congr 1
  calc
    _ = 12*(A/k)*((k:ℝ)^2*load q k) := by rw [load_id]
    _ = _ := by field_simp

theorem pair_sectors_B (ha : 4 ≤ A) (hT : 1 ≤ load q k) (hv : weight v ≤ 1)
    (h : J.HasBudget G d A) (i : Fin (q+1)) :
    SectorBound (small A) (large A) (threshold A) (load q k)
      ((pair J D d v G O F true).fieldAt i) := by
  have he : (pair J D d v G O F true).fieldAt i =
      actual (beam J D d v G O F i) :=
    funext fun V => (beam_basis J D d v G O F V i).symm
  rw [he]
  exact (calibrated_B J D d v G O F ha hT hv h i).sectors

end QuantumSwitch.Accuracy.Optimal.Sectors
