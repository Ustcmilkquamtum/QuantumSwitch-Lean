import Accuracy.Optimal.Precision.Probe

/-!
# Adding calibrated effects with the preceding history held fixed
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
open Moments Recording

variable {q R : ℕ}

namespace Epoch
variable (E : Epoch k K)

theorem value_sum {I : Type} [Fintype I] (V : I → BankValue k K R) (z : ℂ)
    (h : ∀ i, ∑ a, V a (E.bank i) = z • (1 : CMatrix ((E.bank i).bundle R))) :
    (∑ a, E.value (V a)) = z • (1 : CMatrix (E.state R)) := by
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hi : i = j
  · subst j
    rw [← E.value_one,Matrix.sum_apply,Matrix.smul_apply]
    simp only [value,Matrix.blockDiagonal'_apply_eq,← Matrix.sum_apply,h,Matrix.smul_apply]
  · rw [← E.value_one]
    simp [value,Matrix.sum_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hi]

end Epoch

namespace Recording

variable (P : Recording k K q)

theorem sum_inspect (t : Fin (q+1)) (U : Probes k t.val)
    {I : Type} [Fintype I] (V : I → CMatrix (P.live t)) (z : ℂ)
    (hV : ∑ a, V a = z • (1 : CMatrix (P.live t)))
    (h g : History k K t.val) :
    (∑ a, P.inspect t U (V a) h g) = z • P.inspect t U 1 h g := by
  have he : (∑ a, kernel U ⊗ₖ V a) =
      z • (kernel U ⊗ₖ (1 : CMatrix (P.live t))) := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
      ← Finset.mul_sum,← Matrix.sum_apply,hV]
    exact mul_left_comm _ _ _
  rw [inspect]
  simp only [inspect,← Matrix.sum_mul,← Matrix.mul_sum,he,Matrix.mul_smul,Matrix.smul_mul]

theorem inspect_last (s : Fin q) (U : Probes k s.succ.val)
    (hu : U (Fin.last s.val) = 1) (h g : History k K s.succ.val) :
    P.inspect s.succ U 1 h g =
      (1 : CMatrix (PairEnv k K)) (h (Fin.last s.val)) (g (Fin.last s.val)) •
        P.inspect s.castSucc (Path.drop U) 1 (Path.drop h) (Path.drop g) := by
  let x := h (Fin.last s.val)
  let y := g (Fin.last s.val)
  have hx : P.retractAt s 1 1 x y =
      (1 : CMatrix (PairEnv k K)) x y • (1 : CMatrix (P.live s.castSucc)) := by
    rw [retractAt,← Pipe.stitch_back,Matrix.one_kronecker_one,
      Iso.back_one (stitch_iso (P.isoA s) (P.isoB s))]
    ext i j
    by_cases h : x = y <;> simp [Pipe.port,Matrix.one_apply,h]
  erw [inspect_succ,hu,hx,inspect,inspect,Matrix.kronecker_smul,Matrix.mul_smul, Matrix.smul_mul]

end Recording

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)

theorem sum_expect (a : Tag K → Fin q → Option (Tag K)) (t : Fin (q+1))
    (V : Tag K → BankValue k K R) (z : ℂ)
    (hz : ∀ D : Bank k K, D.charge R q q → ∑ b, V b D = z • (1 : CMatrix (D.bundle R)))
    (h g : History k K q) :
    (∑ b, S.expect (a b) t (fun _ => 1) (V b) h g) =
      z * (if cut h t = cut g t then 1 else 0) := by
  let m := fun _ : Fin q => (none : Option (Tag K))
  have he := (S.timeline m t).epoch.value_sum V z (fun i => hz _
    ((S.timeline m t).allowed (by omega) (by omega) i))
  have hs := (S.protocol m).sum_inspect t (cut (fun _ => 1) t)
    (fun b => (S.timeline m t).memory (V b)) z he (cut h t) (cut g t)
  simp_rw [show ∀ b, S.expect (a b) t (fun _ => 1) (V b) h g =
    S.expect m t (fun _ => 1) (V b) h g from fun b => S.expect_irrel _ _ _ _ h g]
  rw [← S.expect_identity m t h g]
  simp only [expect,← Matrix.sum_apply,hs,Window.memory,Epoch.value_one,Matrix.smul_apply,
    smul_eq_mul]
  rfl

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
