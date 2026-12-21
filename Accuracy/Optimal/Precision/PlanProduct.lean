import Accuracy.Optimal.Precision.PhysicalPlan

/-!
# A formula for the two-tape evolution on a sum of product vectors
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript

variable {q : ℕ}

namespace PhysicalPlan

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d) (s : Fin q) (x y : Tape k s.val)
  (a b : Release k) (r : Fin k)

theorem first_at (M : Box k K) (v : L.live s.castSucc → ℂ)
    (u : (L.deck.gate s).firstWire) (l : L.tapes.mid s) :
    (L.first M s *ᵥ v) ((Path.snoc _ _ (a,x),y,r),u,l) =
      ∑ i, ∑ j, (∑ e, (L.deck.gate s).firstCall M e u i * L.tapes.A s (a,l) (e,j)) *
        v ((x,y,r),i,j) := by
  rw [first,rollout_apply]
  simp only [snocA,Equiv.coe_fn_mk,Path.drop_snoc,Path.last_snoc]

theorem second_at (N : Box k K) (v : L.mid s → ℂ)
    (u : L.deck.live s.succ) (l : L.tapes.live s.succ) :
    (L.second N s *ᵥ v) ((Path.snoc _ _ (a,x),Path.snoc _ _ (b,y),r),u,l) =
      ∑ i, ∑ j, (∑ e, (L.deck.gate s).secondCall N e u i * L.tapes.B s (b,l) (e,j)) *
        v ((Path.snoc _ _ (a,x),y,r),i,j) := by
  rw [second,rollout_apply]
  simp only [snocB,Equiv.coe_fn_mk,Path.drop_snoc,Path.last_snoc]

theorem process_sum {I J E H : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype H]
    (A : E → I → ℂ) (B : E → J → ℂ) (U : H → I → ℂ) (V : H → J → ℂ) :
    (∑ i, ∑ j, (∑ e, A e i * B e j) * ∑ h, U h i * V h j) =
      ∑ e, ∑ h, (∑ i, A e i * U h i) * ∑ j, B e j * V h j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv =>
    lhs
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv =>
    lhs
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

variable {H : Type} [Fintype H]
    (M N : Box k K) (v : L.live s.castSucc → ℂ)
    (U : H → L.deck.live s.castSucc → ℂ)
    (V : H → L.tapes.live s.castSucc → ℂ)

theorem first_product
    (hv : ∀ i j, v ((x,y,r),i,j) = ∑ h, U h i * V h j)
    (u : (L.deck.gate s).firstWire) (l : L.tapes.mid s) :
    (L.first M s *ᵥ v) ((Path.snoc _ _ (a,x),y,r),u,l) =
      ∑ e, ∑ h, ((L.deck.gate s).firstCall M e *ᵥ U h) u *
        ∑ j, L.tapes.A s (a,l) (e,j) * V h j := by
  rw [first_at]
  simp only [hv]
  exact process_sum (fun e i => (L.deck.gate s).firstCall M e u i)
    (fun e j => L.tapes.A s (a,l) (e,j)) U V

theorem round_product
    (hv : ∀ i j, v ((x,y,r),i,j) = ∑ h, U h i * V h j)
    (u : L.deck.live s.succ) (l : L.tapes.live s.succ) :
    (L.second N s *ᵥ L.first M s *ᵥ v)
        ((Path.snoc _ _ (a,x),Path.snoc _ _ (b,y),r),u,l) =
      ∑ e, ∑ f, ∑ h, ((L.deck.gate s).apply (M e) (N f) *ᵥ U h) u *
        ∑ i, L.tapes.B s (b,l) (f,i) *
          ∑ j, L.tapes.A s (a,i) (e,j) * V h j := by
  rw [second_at]
  simp only [first_product L s x y a r M v U V hv]
  have ht := process_sum (fun f i => (L.deck.gate s).secondCall N f u i)
    (fun f j => L.tapes.B s (b,l) (f,j))
    (fun p : Env k K × H => (L.deck.gate s).firstCall M p.1 *ᵥ U p.2)
    (fun p i => ∑ j, L.tapes.A s (a,i) (p.1,j) * V p.2 j)
  simp only [Fintype.sum_prod_type (α₁ := Env k K) (α₂ := H)] at ht
  rw [ht,Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun h _ => ?_
  rw [← (L.deck.gate s).calls M N e f,← Matrix.mulVec_mulVec]
  rfl

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
