import Accuracy.Optimal.Moments.Unitary
import Accuracy.Optimal.Moments.Expansion

/-!
# The actual circuit polynomial on arbitrary matrices

Every occurrence of V in the circuit is replaced by the very same
matrix. The polynomial uses the stored pre/post split; there are no
extra conjugated entries even for a classically adaptive protocol.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped Kronecker

variable {k q : ℕ}

namespace Slot
variable {X Y : Register} (S : Slot k X Y)

def plug (g : CMatrix (Data k)) := S.install (S.post * S.frame g)

theorem plug_basis (V : Basis k) : S.plug V.val = S.eval V := (S.eval_eq V).symm

theorem algebraic_frame (a b : S.Wire) : Algebraic (fun g => S.frame g a b) := by
  classical
  by_cases he : b.1 = a.1
  · by_cases ha : S.active a.1
    · simpa [frame,he,ha] using Algebraic.entry a.2 b.2
    · simp [frame,he,ha]
      exact Algebraic.const _
  · simp [frame,Ne.symm he]
    exact Algebraic.const _

theorem algebraic (a : Release k × Y) (b : X) :
    Algebraic (fun g => S.plug g a b) := by
  simp only [plug,install_apply,Matrix.mul_apply]
  exact Algebraic.sum _ fun _ =>
    (Algebraic.sum _ fun _ => (Algebraic.const _).mul (S.algebraic_frame _ _)).mul
      (Algebraic.const _)

theorem plug_split (V : Basis k) (g : CMatrix (Data k)) :
    S.plug (V.val*g) =
      ((1 : CMatrix (Release k)) ⊗ₖ (S.post * S.frame V.val)) *
        ((1 : CMatrix (Release k)) ⊗ₖ S.frame g) * S.pre := by
  rw [plug,install,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_assoc S.post, S.frame_mul]

end Slot

namespace Chain.Split

variable {P : Chain k q} (D : P.Split)

def value (g : CMatrix (Data k)) : (t : Fin (q+1)) → P.Out t → ℂ :=
  Fin.induction (motive := fun t => P.Out t → ℂ)
    (fun o => P.start o.2) (fun s v o =>
      ∑ x : P.X s.castSucc, (D.slot s).plug g (o.1 (Fin.last s.val), o.2) x *
        v (fun i => o.1 i.castSucc,x))

theorem value_succ (g : CMatrix (Data k)) (s : Fin q) (o : P.Out s.succ) :
    D.value g s.succ o = ∑ x : P.X s.castSucc,
      (D.slot s).plug g (o.1 (Fin.last s.val), o.2) x *
       D.value g s.castSucc (fun i => o.1 i.castSucc,x) := by
  unfold value
  rw [Fin.induction_succ]

theorem value_basis (V : Basis k) (t : Fin (q+1)) :
    D.value V.val t = P.state V t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ s ih =>
    funext o
    rw [value_succ,P.state_succ,Slot.plug_basis,D.same,ih]

theorem value_poly (t : Fin (q+1)) :
    ∀ o : P.Out t, Algebraic (fun g => D.value g t o) := by
  induction t using Fin.induction with
  | zero => exact fun o => Algebraic.const (P.start o.2)
  | succ s ih =>
    intro o
    simp only [value_succ]
    exact Algebraic.sum _ fun x => ((D.slot s).algebraic _ x).mul (ih _)

theorem realize_state (t : Fin (q+1)) :
    ∃ (L : Layers) (a : L.Rows (Data k)) (M : Matrix (L.Space (Data k)) (P.Out t) ℂ),
      (∀ V, P.state V t = Layers.onFrame a M V) ∧
      ∀ g, D.value g t = Layers.sample a M g := by
  obtain ⟨L,a,M,h⟩ := realize (fun g => D.value g t) (D.value_poly t)
  exact ⟨L,a,M,fun V => (D.value_basis V t).symm.trans (h V.val),h⟩

end Chain.Split
end QuantumSwitch.Accuracy.Optimal.Moments
