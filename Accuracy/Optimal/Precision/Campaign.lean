import Accuracy.Optimal.Precision.Costs
import Accuracy.Optimal.Precision.Detection

/-!
# The private recording as the fixed capture in the differentiated comparison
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

open Moments Capture

namespace Recording

variable {q : ℕ} (P : Recording k K q) (d : P.live 0) (C : Circuit k K (2*q))

abbrev HistorySpace (E : Register) := Tape k q × P.End × E

def capture : Capture C (P.HistorySpace C.env) where
  W := Iso.perm ((P.write d) ⊗ₖ (1 : CMatrix C.env))
    (Equiv.prodAssoc _ _ _).symm (Equiv.refl _)
  iso := Iso.perm_iso (by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      P.write_iso,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]) _ _

def combine (E : Register) :
    (Fin k × Hidden k (P.HistorySpace E)) ≃ P.Output E where
  toFun u := (u.2.1.1,u.2.1.2.1,u.2.1.2.2,u.1,u.2.2)
  invFun v := (v.2.2.2.1,(v.1,v.2.1,v.2.2.1),v.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem capture_store (f : Trace C × Pair k → ℂ) (u : Fin k × Hidden k (P.HistorySpace C.env)) :
    (P.capture d C).close f u = P.store d f (P.combine C.env u) := by
  simp [capture,close,store,combine,Iso.perm,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

def aMark (B : ℝ) (E : Register) (s : Fin q) (l m : Pair k) : CMatrix (P.HistorySpace E) :=
  markSite s K B (unit (l.1,m.1) (l.2,m.2)) ⊗ₖ (1 : CMatrix (P.End × E))

theorem transfer_at (B : ℝ) (E : Register) (s : Fin q)
    (u v : Fin k × Hidden k (P.HistorySpace E)) :
    P.transfer E B s (P.combine E u) (P.combine E v) =
      P.aMark B E s (u.1,v.1) (u.2.2,v.2.2) u.2.1 v.2.1 := by
  rcases u with ⟨i,⟨t,l,e⟩,r⟩
  rcases v with ⟨j,⟨w,h,f⟩,z⟩
  simp only [transfer,Matrix.sum_apply,pin,combine,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    unit,Matrix.single_apply,ite_and]
  simp [aMark,unit,Matrix.one_apply,ite_and,mul_ite]
  split_ifs <;> rfl

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
