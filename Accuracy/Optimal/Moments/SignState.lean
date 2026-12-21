import Accuracy.Optimal.Moments.SignChain

/-! # A sign on the live chain is a product on the released tape -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

def tintAt (t : Fin (q+1)) (u : Tape k t.val) :=
  ∏ i : Fin t.val, phase I ⟨i.val,i.isLt.trans_le (Nat.le_of_lt_succ t.isLt)⟩ (u i)

def tint (u : Tape k q) := ∏ i, phase I i (u i)

theorem tint_norm (u : Tape k q) : ‖tint I u‖ = 1 := by
  simp [tint,norm_prod,phase_norm]

theorem tint_unit (u : Tape k q) : star (tint I u) * tint I u = 1 := by
  rw [tint,show star (∏ i, phase I i (u i)) = ∏ i, star (phase I i (u i)) from
    map_prod (starRingEnd ℂ) _ _,← Finset.prod_mul_distrib]
  simp only [phase_unit,Finset.prod_const_one]

theorem state (P : Chain k q) (V : Basis k) (t : Fin (q+1)) (u : P.Out t) :
    (twist I P).state V t u = tintAt I t u.1 * P.state V t u := by
  induction t using Fin.induction with
  | zero =>
    have ht : tintAt I (0 : Fin (q+1)) u.1 = 1 :=
      Finset.prod_eq_one (fun i _ => Fin.elim0 i)
    rw [ht,one_mul]
    rfl
  | succ s ih =>
    have hp : tintAt I s.succ u.1 = tintAt I s.castSucc (fun i => u.1 i.castSucc) *
        phase I s (u.1 (Fin.last s.val)) := by
      exact Fin.prod_univ_castSucc (fun i : Fin (s.val+1) =>
        phase I ⟨i.val,i.isLt.trans_le s.isLt⟩ (u.1 i))
    erw [Chain.state_succ (twist I P) V s u,Chain.state_succ P,hp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [ih (fun j => u.1 j.castSucc,i)]
    change phase I s (u.1 (Fin.last s.val)) * P.step s V (u.1 (Fin.last s.val),u.2) i * _ = _
    ring

def color {T : Type} (v : Tape k q × T → ℂ) : Tape k q × T → ℂ :=
  fun x => tint I x.1 * v x

theorem run (P : Chain k q) (V : Basis k) : (twist I P).run V = color I (P.run V) :=
  funext fun x => state I P V (Fin.last q) x

theorem color_weight {T : Type} [Fintype T] (v : Tape k q × T → ℂ) :
    weight (color I v) = weight v := by
  simp only [weight,color,norm_mul,tint_norm,one_mul]

theorem color_memory {T D : Type} [Fintype T] (N : Matrix D T ℂ) (v : Tape k q × T → ℂ) :
    ((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ color I v =
      color I (((1 : CMatrix (Tape k q)) ⊗ₖ N) *ᵥ v) := by
  funext x
  simp only [color,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by
    simp only [Matrix.kroneckerMap_apply,Matrix.one_apply]
    by_cases h : x.1 = y.1
    · rw [h]; ring
    simp [h]


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
