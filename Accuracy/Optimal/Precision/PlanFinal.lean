import Accuracy.Optimal.Precision.PlanRun

/-!
# The unrestricted plan output is the original captured amplitude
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

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
  (L : PhysicalPlan C P d)

def place (x y : Tape k q) (r : Fin k) (o : WireOut k K) (m : L.tapes.End)
    (e : C.env) : Final C P :=
  (o,(x,L.display.live (Fin.last q) (y,m),e),r)

theorem terminal_place (x y : Tape k q) (r : Fin k) (o : WireOut k K)
    (m : L.tapes.End) (e : C.env) :
    L.terminal (L.place x y r o m e) = ((x,y,r),(e,o),m) :=
  L.terminal.apply_symm_apply ((x,y,r),(e,o),m)

theorem close_apply (v : L.live (Fin.last q) → ℂ) (x y : Tape k q)
    (r : Fin k) (o : WireOut k K) (m : L.tapes.End) (e : C.env) :
    (L.close *ᵥ v) (L.place x y r o m e) =
      ∑ i, L.deck.last e o i * v ((x,y,r),i,m) := by
  change (∑ p : Transcript k q q × L.deck.live (Fin.last q) × L.tapes.End,
    L.close (L.place x y r o m e) p * v p) = _
  rw [Fintype.sum_prod_type]
  simp only [close,Iso.perm,Matrix.of_apply,L.terminal_place,Equiv.refl_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  simp [Iso.expose,mul_ite,ite_mul]

variable [NeZero k] [NeZero K] (G : Geometry k) (O : Angles k K)
    (F : Frames k K) (D : Fin (2*q) → Box k K) (p : Trial K)

omit [NeZero k] [NeZero K] in
theorem final_row (r : Fin k) (o : WireOut k K)
    (h : Fin (2*q) → Env k K) (e : C.env) :
    (L.deck.last e *ᵥ L.vectors D (L.start p) r (Fin.last q) (pairs _ q h)) o =
      runVec (physical C D) (input k p) (h,e) (o,r) := by
  rw [vectors,start,L.deck.ray_amp,L.exact_amp]
  simp [runVec,Matrix.mulVec,dotProduct,Fintype.sum_prod_type (α₁ := WireOut k K)
    (α₂ := Fin k),Matrix.one_apply,mul_ite,ite_mul,physical,lines]

theorem result (p : Trial K) :
    L.close *ᵥ L.run G O F D (L.start p) (Fin.last q) =
      (P.capture d C).emit p (physical C D) := by
  funext u
  obtain ⟨⟨⟨x,y,r⟩,⟨e,o⟩,m⟩,rfl⟩ := L.terminal.symm.surjective u
  change (L.close *ᵥ _) (L.place x y r o m e) = _
  erw [L.close_apply]
  simp only [run_value,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hr := P.capture_store d C
    (fun u => runVec (physical C D) (input k p) u.1 (o,u.2.2)) (0,(x,L.display.live (Fin.last q) (y,m),e),r)
  refine Eq.trans ?_ hr.symm
  refine Fintype.sum_equiv (pairs (Env k K) q).symm _ _ fun h => ?_
  have he := L.final_row D p r o ((pairs (Env k K) q).symm h) e
  rw [Equiv.apply_symm_apply] at he
  simp only [Recording.write,Iso.perm,Matrix.of_apply,
    Recording.combine,Equiv.coe_fn_mk,Equiv.refl_apply,Equiv.apply_symm_apply,← he]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold DoubleTape.Identifies.archive; ring

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
