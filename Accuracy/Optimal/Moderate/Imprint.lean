import Accuracy.Optimal.Moderate.SocketShift

/-! # The exact one-site action of each oriented insertion -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

def Letter.src (d : Letter) : Bit := if d.adj then d.face else 1-d.face

def Letter.dst (d : Letter) : Bit := if d.adj then 1-d.face else d.face

def imprint (d : Letter) (t : Fin n) : Module.End ℂ (Dense k n G) :=
  push (Matrix.of fun r j => writeSite t (overwriteMark (d.entry r j)))

theorem push_inked (d : Letter) (v : Dense k n G) :
    push (d.inked X Y) v = ∑ t ∈ d.slots X Y, imprint d t v := by
  apply panel_ext
  intro i
  simp only [map_sum,imprint,panel_push,Letter.inked,Matrix.of_apply,LinearMap.sum_apply]
  rw [Finset.sum_comm]

theorem imprint_apply (d : Letter) (t : Fin n) (v : Dense k n G) (r : Pair k)
    (x : Words n (Ink k)) (g : G) :
    imprint d t v (r,x,g) = ∑ j,
      if x t = letterSite 1 (d.entry r j).1 then
        8 * v (j,update x t (letterSite 0 (d.entry r j).2),g)
      else 0 := by
  change panel r (push _ v) (x,g) = _
  rw [panel_push,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,writeSite_apply]
  simp [overwriteMark,Matrix.single_apply,ite_and,ite_mul,panel,eq_comm]

theorem cloud_imprint [NeZero k] (c : Pattern n) (d : Letter) (t : Fin n) (v : Dense k n G) :
    cloud c (imprint d t v) =
    if c t = live 1 d.dst then
      (8 * k : ℂ) • bellMove d.adj t (cloud (update c t (live 0 d.src)) v)
    else 0 := by
  funext ⟨x,g⟩
  rw [cloud_apply,imprint_apply,Fintype.sum_prod_type]
  rcases d with ⟨a,_|_⟩ <;>
    simp only [Letter.entry,Letter.direct,Letter.src,Letter.dst,letterSite,stained,ite_false,ite_true,
      Bool.false_eq_true,Prod.swap_prod_mk,Prod.mk.injEq,ite_and] <;>
    split_ifs <;> simp_all [bellMove_scaled,cloud_shift_forward,cloud_shift_reverse,socket,
      Finset.sum_ite_irrel,eq_comm]


end QuantumSwitch.Accuracy.Optimal.Moderate
