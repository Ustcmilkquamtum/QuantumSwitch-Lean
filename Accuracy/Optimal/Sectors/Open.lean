import Accuracy.Optimal.Sectors.Carry
import Accuracy.Optimal.Sectors.Transport

/-! # Separating the A call at a cut inside an adaptive pair -/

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

def append (M : Matrix (Release k × Y) X ℂ) (v : Tape k n × X → ℂ) :
    Tape k (n+1) × Y → ℂ := fun o => ∑ x,
  M (o.1 (Fin.last n),o.2) x * v (fun i => o.1 i.castSucc,x)

theorem append_weight {M : Matrix (Release k × Y) X ℂ} (hi : Mᴴ * M = 1)
    (v : Tape k n × X → ℂ) : weight (append M v) = weight v := by
  have he : (fun i => append M v (peel (Release k) Y n i)) =
      ((1 : CMatrix (Tape k n)) ⊗ₖ M) *ᵥ v := by
    funext ⟨x,r,y⟩
    simp [append,peel,Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]
  rw [← weight_reindex (peel (Release k) Y n),he,iso_weight (Iso.left _ hi)]

theorem append_poly (M : Matrix (Release k × Y) X ℂ) {F : Field k n X}
    (hp : ∀ x, Algebraic (fun g => F g x)) (o : Tape k (n+1) × Y) :
    Algebraic (fun g => append M (F g) o) :=
  Algebraic.sum _ fun _ => (Algebraic.const _).mul (hp _)

theorem append_carry (D : Matrix Z Y ℂ) (M : Matrix (Release k × Y) X ℂ)
    (v : Tape k n × X → ℂ) :
    append (((1 : CMatrix (Release k)) ⊗ₖ D) * M) v = carry D (append M v) := by
  funext ⟨p,y⟩
  rw [carry_at]
  simp only [append,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_mul,
    Finset.mul_sum,mul_assoc,zero_mul,one_mul,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

variable {K : ℕ} [NeZero k] [NeZero K] {E : Register}
variable (J : Recording k K q) (D : Deck (Device k K) X Y E q)
  (d : J.live 0) (v : D.live 0 → ℂ)
  (G : Geometry k) (O : Angles k K) (F : Frames k K)

omit [NeZero k] [NeZero K] in
abbrev Between (s : Fin q) : Register := (D.gate s).firstWire.tensor (J.mid s)

def between (b : Bool) (s : Fin q) : FrameFn k (s.val+1) (Between J D s) := fun V =>
  append (Y:=Between J D s) (X:=(D.live s.castSucc).tensor (J.live s.castSucc))
    ((D.gate s).opened (boxA G O (scene F b V)) (J.A s))
    ((pair J D d v G O F b).state V s.castSucc)

theorem pair_next (b : Bool) (V : Basis k) (s : Fin q) :
    (pair J D d v G O F b).state V s.succ =
      carry (Y:=(D.live s.succ).tensor (J.live s.succ))
        (X:=Between J D s) ((D.gate s).closed (boxB (scene F b V)) (J.B s))
        (between J D d v G O F b s V) := by
  let a := boxA G O (scene F b V)
  let e := boxB (scene F b V)
  let P := pair J D d v G O F b
  let U := (D.live s.castSucc).tensor (J.live s.castSucc)
  let W := (D.live s.succ).tensor (J.live s.succ)
  have hh := append_carry (k:=k) (n:=s.val) (X:=U) (Y:=Between J D s) (Z:=W)
    ((D.gate s).closed e (J.B s)) ((D.gate s).opened a (J.A s)) (P.state V s.castSucc)
  have hi := congrArg (fun M : Matrix (Release k × W) U ℂ =>
    append (X:=U) (Y:=W) (n:=s.val) M (P.state V s.castSucc))
    ((D.gate s).interaction_parts a e (J.A s) (J.B s))
  exact (funext fun p => P.state_succ V s p).trans (hi.trans hh)

end QuantumSwitch.Accuracy.Optimal.Sectors
