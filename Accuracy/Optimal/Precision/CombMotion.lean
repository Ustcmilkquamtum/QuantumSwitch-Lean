import Accuracy.Optimal.Precision.BoxMotion
import Accuracy.Optimal.Precision.PhysicalEntries
import Accuracy.Lower.Frame.ProductRule

/-!
# Product rule on the original adaptive schedule

The linear map `atCall` changes one query, including its private label.
The sum `differentiate` acts on families of changes, so inverse-link
compensation can be applied at each occurrence before summing.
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

variable {n : ℕ}

abbrev Operators (C : Circuit k K n) := Trace C → CMatrix (WireOut k K)

variable (C : Circuit k K n) (D : Fin n → Box k K)

theorem updated_line (s : Fin n) (M : Box k K) (e : Trace C) :
    physical C (update D s M) e =
      slotMap C (fun t => D t (e.1 t)) s e.2 (M (e.1 s)) := by
  have he : (fun t => update D s M t (e.1 t)) =
      update (fun t => D t (e.1 t)) s (M (e.1 s)) := by
    funext t
    by_cases h : t = s <;> simp [h]
  exact congrArg (fun f => C.amp f e.2) he

def atCall (s : Fin n) : Box k K →ₗ[ℂ] Operators C where
  toFun M := physical C (update D s M)
  map_add' M N := by funext e; simp only [updated_line,Pi.add_apply,map_add]
  map_smul' z M := by funext e; simp only [updated_line,Pi.smul_apply,map_smul,RingHom.id_apply]

def differentiate : (Fin n → Box k K) →ₗ[ℂ] Operators C where
  toFun M := ∑ s, atCall C D s (M s)
  map_add' M N := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' z M := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem differentiate_apply (M : Fin n → Box k K) (e : Trace C) (y x : WireOut k K) :
    differentiate C D M e y x =
      ∑ s, C.amp (update (fun t => D t (e.1 t)) s (M s (e.1 s))) e.2 y x := by
  change (∑ s, atCall C D s (M s)) e y x = _
  simp only [Finset.sum_apply,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg (fun A => A y x) (updated_line C D s (M s) e)

namespace World

variable [NeZero k]
  {L : Label K} {c d : Bit} {p : Pair k}
  {X A H : World k K → Fin n → Box k K}

omit [NeZero k] in
theorem cont_differentiate
    (hX : ∀ t e y z, Continuous (fun w => X w t e y z))
    (hA : ∀ t e y z, Continuous (fun w => A w t e y z))
    (e : Trace C) (y z : WireOut k K) :
    Continuous (fun w => differentiate C (X w) (A w) e y z) := by
  simp only [differentiate_apply]
  refine continuous_finsetSum _ fun s _ =>
    continuous_amp C (fun t w => update (fun j => X w j (e.1 j)) s (A w s (e.1 s)) t)
      (fun t u v => ?_) e.2 y z
  by_cases h : t = s
  · subst t
    simp only [update_self]
    exact hA _ _ _ _
  · simp only [update_of_ne h]
    exact hX _ _ _ _

theorem motion_physical
    (h : ∀ t e y z, Motion L c d p (fun w => X w t e y z)
      (fun w => A w t e y z) (fun w => H w t e y z))
    (e : Trace C) (y z : WireOut k K) :
    Motion L c d p (fun w => physical C (X w) e y z)
      (fun w => differentiate C (X w) (A w) e y z)
      (fun w => differentiate C (X w) (H w) e y z) := by
  refine ⟨continuous_amp C (fun t w => X w t (e.1 t))
    (fun s i j => (h s (e.1 s) i j).value) e.2 y z,
    cont_differentiate C (fun t e i j => (h t e i j).value)
      (fun t e i j => (h t e i j).forward) e y z,
    cont_differentiate C (fun t e i j => (h t e i j).value)
      (fun t e i j => (h t e i j).reverse) e y z,fun w => ?_⟩
  simp only [differentiate_apply]
  exact amp_deriv C (fun t V => X (update w L V) t (e.1 t))
    (fun t V => A (update w L V) t (e.1 t))
    (fun t V => H (update w L V) t (e.1 t))
    (fun t i j => (h t (e.1 t) i j).localD w) e.2 y z

variable [NeZero K] (l : Label K) (G : Geometry k) (O : Angles k K)
  (F : Frames k K) (c d : Bit) (p : Pair k)

def sweep : Operators C :=
  differentiate C (fills G O F) (fun t => change l G O F c d p t.val)

theorem motion_source (e : Trace C) (y z : WireOut k K) :
    Motion l c d p (fun w => source C G O (frames w) e y z)
      (fun w => sweep C l G O (frames w) c d p e y z)
      (fun w => sweep C l G O (frames w) d c p.swap e y z) :=
  motion_physical C (X := fun w => fills G O (frames w))
    (A := fun w t => change l G O (frames w) c d p t.val)
    (H := fun w t => change l G O (frames w) d c p.swap t.val)
    (motion_fills l G O c d p) e y z

end World

end QuantumSwitch.Accuracy.Optimal.Precision
