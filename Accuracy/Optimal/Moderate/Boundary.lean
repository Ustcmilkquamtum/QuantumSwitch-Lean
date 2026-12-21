import Accuracy.Optimal.Moderate.RealizeMarks
import Accuracy.Optimal.Moderate.ClosedMarked

/-! # Placing the visible indices at the ends of a marked product -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {k n : ℕ} {G : Type} {t s : Fin n} {C : Protocol k n}
  {D : Fin n → Geometry k} {X Y : Finset (Fin n)}

abbrev Reserve (C : Protocol k n) := Pair k × Ancilla C

def edge (b : Bit) (u : State C) (r : Pair k) : Sheet n (Private k) (Reserve C) :=
  fun z =>
    if b = 0 then
      if r.2 = z.2.1.2 then pin z.2.1.1 r.1 u (z.1,z.2.2) else 0
    else
      if r.1 = z.2.1.1 then pin z.2.1.2 r.2 u (z.1,z.2.2) else 0

theorem edge_act (b : Bit) (u : State C) (r : Pair k) (M : PrivateFactors k n) :
    edge b (act C M u) r = fibres M (edge b u r) := by
  funext ⟨x,⟨i,j⟩,g⟩
  rw [fibres_apply]
  simp only [edge,pin_act,fibres_apply]
  split_ifs <;> simp

theorem edge_pair (u v : State C) (m r : Pair k) :
    overlap (edge 0 u r) (edge 1 v m) =
      overlap (pin m.1 r.1 u) (pin r.2 m.2 v) := by
  rw [overlap,overlap,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [edge,ite_true,show (1:Bit) ≠ 0 by decide,ite_false,apply_ite (conj : ℂ → ℂ),
    map_zero,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [Fintype.sum_prod_type]

def endpoint (D : Fin n → Geometry k) (b : Bit) (u : State C) (r : Pair k) :=
  fibres (fun t => labelled (D t)) (edge b u r)

def testPrint [Fintype G] (u : Print k n G) : Print k n G →ₗ[ℂ] ℂ where
  toFun v := overlap u v
  map_add' _ _ := overlap_add_right _ _ _
  map_smul' _ _ := overlap_smul_right _ _ _

variable [NeZero k]

theorem print_endpoint (p : ℝ) (A B : Location k n) (b : Bit) (r : Pair k) :
    printMap (layout A B) (emptyTape k n) (edge b (stripped C p A.raw B.raw b 0) r) =
      endpoint (layout A B) b (stripped C p A B b 0) r := by
  rw [endpoint,stripped_lift C p A B b 0,edge_act,print_empty]
  rfl

theorem readings_edge (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (m u : Pair k) (z : Tape k n) :
    readings C p A B m u z =
      overlap (endpoint (layout A B) 0 (stripped C p A B 0 0) u)
        (printMap (layout A B) z (edge 1 (stripped C p A.raw B.raw 1 0) m)) := by
  rw [readings,readTape_raw,← print_endpoint,print_pair,← edge_act,edge_pair,
    exchange_pin _ _ m u,exchange_act]

theorem term_edge (C : Protocol k n) (p : ℝ) (A B : Location k n)
    (w : List Bool) (m l u r : Pair k) :
    term X Y w (readings C p A B) m l u r =
    overlap (endpoint (layout A B) 0 (stripped C p A B 0 0) u)
      (plusB.inked X Y u r (printedPath k X Y w l m
        (endpoint (layout A B) 1 (stripped C p A B 1 0) m))) := by
  let f := testPrint (endpoint (layout A B) 0 (stripped C p A B 0 0) u)
  let v := edge 1 (stripped C p A.raw B.raw 1 0) m
  have hr : readings C p A B m u = fun z => f (printMap (layout A B) z v) :=
    funext (readings_edge C p A B m u)
  have h := ((represents_path (G := Reserve C) (k := k) (X := X) (Y := Y) w l m).letter
    (X := X) (Y := Y) plusB u r).act (layout A B) f v (emptyTape k n)
  rw [Module.End.mul_apply,Module.End.mul_apply,← hr] at h
  rw [term,h]
  dsimp only [v]
  rw [print_endpoint]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
