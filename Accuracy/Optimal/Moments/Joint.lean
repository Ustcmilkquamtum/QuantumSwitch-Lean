import Accuracy.Optimal.Moments.TestFamily
import Accuracy.Optimal.Moments.Coarse

/-! # The record and derivative actions on a single tensor space -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {U' : Type} [Fintype U'] [DecidableEq U']

theorem separated (A : CMatrix H) (B : CMatrix U') :
    Commute (A ⊗ₖ (1 : CMatrix U')) ((1 : CMatrix H) ⊗ₖ B) := by
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

def joint (u : Axes k) (n : ℕ) (D : WordAct (Data k) H) : Couple k (H × Tape k n) where
  side s := if s then D.right (Tape k n) else (u.rep n).left H
  split s G i j := by
    cases s
    · exact (separated (D.unit i j) ((u.rep n).act G)).symm
    exact separated (D.act G) ((u.rep n).unit i j)
  independent s u' v' i j := by
    cases s
    · exact (separated (D.unit i j) ((u.rep n).unit u' v')).symm
    exact separated (D.unit u' v') ((u.rep n).unit i j)

def toTape (k n : ℕ) (X : Register) (H : Type) :
    (Tape k n × X × H) ≃ (X × H × Tape k n) :=
  ⟨fun i => (i.2.1,i.2.2,i.1),fun i => (i.2.2,i.1,i.2.1),fun _ => rfl,fun _ => rfl⟩

omit [Fintype H] in
theorem toTape_entry (X : Register) (A : CMatrix (Tape k n)) (i j : Tape k n × X × H) :
    liftOp X ((1 : CMatrix H) ⊗ₖ A) (toTape k n X H i) (toTape k n X H j) =
      (A ⊗ₖ (1 : CMatrix (X × H))) i j := by
  rcases i with ⟨v,x,s⟩
  rcases j with ⟨w,y,t⟩
  by_cases h : x = y <;> simp [liftOp,toTape,Matrix.one_apply,h]

namespace Axes
variable (u : Axes k) (n : ℕ) (D : WordAct (Data k) H)

theorem joint_law {F : Sample k → CMatrix H} (h : Law D F) (s : Bool) :
    ∃ F', Law ((joint u n D).side s) F' := by
  cases s
  · obtain ⟨G,hG⟩ := u.law n
    exact ⟨_,hG.left H⟩
  exact ⟨_,h.right (Tape k n)⟩

theorem joint_weight (c e : Bit) (v : X × H × Tape k n → ℂ) :
    weight (((joint u n D).side false).column X c e *ᵥ v) =
      Column.mass (u.transfer n (X × H) c e) 1 (v ∘ toTape k n X H) := by
  rw [WordAct.column_weight]
  simp only [Column.mass_succ,Column.mass_zero,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact relabel_weight (toTape k n X H) (toTape k n X H)
    (toTape_entry X ((u.rep n).unit (c,i) (e,j))) v

variable [NeZero k] (hl : 1 ≤ ℓ)

include hl in
theorem joint_column (X : Register) (c e : Bit) :
    Satisfies k ((joint u n D).checks ℓ) (price k ℓ c e)
      (((joint u n D).side false).column X c e) := by
  intro j B v hj hv
  have hb := (joint u n D).test_nn hl hv
  rw [joint_weight,← Couple.price_toll hl]
  have he : weight (v ∘ toTape k n X H) = weight v := weight_reindex _ v
  rw [← he]
  refine u.column_bound _ _ _ hl hj hb ?_
  intro G hG
  exact (relabel_energy (toTape k n X H) (toTape_entry X ((u.rep n).act G)) v).symm.le.trans
    (hv _ (Or.inl ⟨G,hG,rfl⟩))

def jointProbes {F : Sample k → CMatrix H} (h : Law D F) :
    Probes k ((joint u n D).alphabet hl) where
  test := (joint u n D).checks ℓ
  one := (joint u n D).checks_one hl
  slide := (joint u n D).checks_move hl
  crude := (joint u n D).crude hl
  bound := by
    intro X Y a T hT
    change (joint u n D).Array ℓ a T at hT
    cases hT with
    | grid W s c e r =>
      obtain ⟨G,hG⟩ := u.joint_law n D h s
      exact Or.inl ((joint u n D).grid_satisfies hl W s c e r hG)
    | col _ c e => exact Or.inl (u.joint_column n D hl X c e)
    | row _ c e =>
      rw [Matrix.conjTranspose_conjTranspose]
      exact Or.inr (u.joint_column n D hl Y c e)

end Axes

end QuantumSwitch.Accuracy.Optimal.Moments
