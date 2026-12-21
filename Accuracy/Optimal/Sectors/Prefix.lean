import Accuracy.Optimal.Sectors.Transport

/-! # Growth through an arbitrary number of adaptive pairs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable {P : Chain k q} {V : Basis k} {b : ℝ}

theorem prefix_bound (hw : weight P.start ≤ 1) (hb : 0 ≤ b)
    (hg : ∀ s, Bound (1+b) (P.step s V)) (i : Fin (q+1)) :
    weight (P.state V i) ≤ (1+b)^i.val := by
  induction i using Fin.induction with
  | zero =>
    have he := P.energy_zero V 1 1
    rw [power_one,Matrix.one_kronecker_one,energy_one] at he
    change weight (P.state V 0) ≤ (1+b)^(0:ℕ)
    rw [pow_zero]
    exact ((energy_one (P.state V 0)).symm.trans he).le.trans hw
  | succ s ih =>
    have he : (fun j => P.state V s.succ (P.peelAt s j)) =
        ((1 : CMatrix (Tape k s.val)) ⊗ₖ P.step s V) *ᵥ P.state V s.castSucc := by
      funext ⟨x,r,y⟩
      rw [P.state_last]
      simp [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Matrix.one_apply,
        Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]
    rw [← weight_reindex (P.peelAt s),he,Fin.val_succ,pow_succ']
    exact ((hg s).tensor_left _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem prefix_exp (hw : weight P.start ≤ 1) (hb : 0 ≤ b)
    (hg : ∀ s, Bound (1+b) (P.step s V)) (i : Fin (q+1)) :
    weight (P.state V i) ≤ Real.exp (b*q) := by
  refine (prefix_bound hw hb hg i).trans ?_
  have he : 1+b ≤ Real.exp b := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,mul_comm]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hb

open Precision

set_option synthInstance.maxSize 32768
variable {K R : ℕ} [NeZero k] [NeZero K] {E : Register}


variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

theorem norm_pair (hv : weight v ≤ 1) (e : Bool) (U : Basis k) (i : Fin (q+1)) :
    weight ((pair J D d v G O F e).state U i) ≤ 1 := by
  have ha (s : Fin q) : Bound (1+0) ((pair J D d v G O F e).step s U) := by
    have hu := boxB_iso (scene F e U)
    apply pair_le _ (boxA_iso G O (scene F e U)) _ (J.isoA s) (J.isoB s)
    rw [hu,add_zero,one_smul]
  simpa using prefix_exp (P:=pair J D d v G O F e) ((seed_norm J D d v).le.trans hv)
    (by norm_num : (0:ℝ) ≤ 0) ha i

end QuantumSwitch.Accuracy.Optimal.Sectors
