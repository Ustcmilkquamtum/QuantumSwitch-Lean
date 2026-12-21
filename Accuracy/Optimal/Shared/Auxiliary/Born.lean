import Accuracy.Optimal.Shared.Auxiliary.Outcomes

/-! # Equality of the pullback cost and the sum over terminal vectors -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {m n q R : ℕ} {Q : CMatrix T} {d : Bool} {X : Register} {P : Retirer T R}
  {ph pa : ℝ}

namespace Program

theorem realForm_pull {A B : Type} [Fintype A] [Fintype B]
    (U : Matrix B A ℂ) (V : CMatrix B) (ξ : A → ℂ) :
    realForm V (U *ᵥ ξ) = realForm (Uᴴ * V * U) ξ := by
  rw [realForm,realForm,star_mulVec,← dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem realForm_sum {I A : Type} [Fintype I] [Fintype A]
    (V : I → CMatrix A) (ξ : A → ℂ) :
    realForm (∑ i, V i) ξ = ∑ i, realForm (V i) ξ := by
  simp only [realForm,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]

omit [Nonempty T] in
theorem cost_sum {I : Type} [Fintype I] (L : I → Multiset (Leaf T)) (f : Test T) :
    ((Finset.univ.val.bind L).map (Leaf.cost f)).sum =
      ∑ i, ((L i).map (Leaf.cost f)).sum := by
  rw [Multiset.map_bind,Multiset.sum_bind]
  rfl

theorem born (p : P.Program d q m n Q X) (hq : IsStarProjection Q)
    (ph pa : ℝ) (f : Test T) (D : List (T → ℂ)) (ξ : Wires T X m n → ℂ) :
    ((p.outcomes ph pa D ξ).map (Leaf.cost f)).sum = p.mass ph pa f ξ := by
  induction p generalizing D with
  | stop =>
    simp only [outcomes,Multiset.map_singleton,Multiset.sum_singleton,Leaf.cost,
      realForm_pull,keep_effect _ _ _ _ hq,mass,pull]
  | skip p ih =>
    rw [outcomes,mass,pull]
    exact ih hq D ξ
  | branch Y A h p ih =>
    rw [outcomes,cost_sum,mass,pull,realForm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i hq,mass,realForm_pull]
  | @send q m n Q X p ih =>
    rw [outcomes,cost_sum,mass,pull,realForm_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split
    next he => simp [submit,he,wireMap,realForm]
    next => rw [ih r (post_proj (P.rule n) d hq r),mass,realForm_pull]

theorem probability (p : P.Program d q 0 0 1 X)
    (hr : 0 < R) (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph+pa ≤ 1)
    (ξ : Wires T X 0 0 → ℂ) :
    ((p.outcomes ph pa [] ξ).map (fun z => lengthSq z.vec)).sum = lengthSq ξ := by
  have he := p.born (IsStarProjection.one _) ph pa (fun _ => 1) [] ξ
  rw [p.mass_total hr hh ha ht] at he
  exact (congrArg Multiset.sum (congrArg (fun f => (p.outcomes ph pa [] ξ).map f)
    (funext leaf_total).symm)).trans he

def badVector (h : ℕ) (z : Leaf T) : Wires T z.external z.released z.helpers → ℂ :=
  factor z.external (bad T h z.released) (1 : CMatrix (Words z.helpers T)) *ᵥ z.vec

omit [Nonempty T] in
theorem bad_cost (h : ℕ) (z : Leaf T) : z.cost (bad T h) = lengthSq (badVector h z) := by
  have hp : IsStarProjection (bad T h z.released) := (rowCut_proj T _ _).one_sub
  have he : (bad T h z.released)ᴴ = bad T h z.released := hp.isSelfAdjoint
  let A := factor z.external (bad T h z.released) (1 : CMatrix (Words z.helpers T))
  have ha : Aᴴ * A = A := by
    simp only [A,factor,Matrix.conjTranspose_kronecker,he,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hp.isIdempotentElem.eq,Matrix.one_mul]
  change realForm A z.vec = lengthSq (A *ᵥ z.vec)
  rw [← realForm_one (A *ᵥ z.vec),realForm_pull,Matrix.mul_one,ha]

theorem exceptional_sum (p : P.Program true q 0 0 1 X)
    (hr : Fintype.card T ≤ R) (hh : 0 < ph) (ha : 0 < pa) (ht : ph+pa ≤ 1)
    {h : ℕ} (hle : multiplier ph pa * R ≤ h) (ξ : Wires T X 0 0 → ℂ) :
    ((p.outcomes ph pa [] ξ).map (fun z => lengthSq (badVector h z))).sum ≤
      Real.exp (-(R : ℝ)) * lengthSq ξ := by
  rw [← show Leaf.cost (bad T h) = _ from funext (bad_cost h),
    p.born (IsStarProjection.one _)]
  exact p.exceptional hr hh ha ht hle ξ

end Program

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
