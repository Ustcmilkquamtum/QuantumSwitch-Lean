import Accuracy.Optimal.Moments.Circuit

/-!
# Removing the visible output frame at one site

The same matrix is applied on every active copy. A copy can be
inactive. The record register is outside the visible frame and the
following isometry is the identity on that register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame

/-- Fixed pre- and postprocessing of a frame, allowing arbitrary live memory. -/
structure Slot (k : ℕ) (X Y : Register) where
  H : Register
  active : H → Prop
  pre : Matrix (Release k × H × Data k) X ℂ
  post : Matrix Y (H × Data k) ℂ

namespace Slot

variable {k : ℕ} {X Y : Register} (S : Slot k X Y)

abbrev Wire := S.H × Data k
abbrev Front := Release k × S.Wire

open scoped Classical in
def frame (V : CMatrix (Data k)) : CMatrix S.Wire :=
  Matrix.of fun a b => if a.1 = b.1 then
    (if S.active a.1 then V else 1) a.2 b.2 else 0

open scoped Classical in
def d (i j : Data k) : CMatrix S.Wire :=
  Matrix.of fun a b => if a.1 = b.1 ∧ S.active a.1 ∧ a.2 = i ∧ j = b.2 then 1 else 0

def eval (V : Basis k) : Matrix (Release k × Y) X ℂ :=
  Matrix.of fun o x =>
    ∑ a : S.Wire, ∑ b : S.Wire,
      S.post o.2 a * S.frame V.val a b * S.pre (o.1,b) x

def Isometric : Prop :=
  S.preᴴ * S.pre = 1 ∧ S.postᴴ * S.post = 1

theorem frame_poly (a b : S.Wire) :
    Chain.Polynomial (k := k) (fun V => S.frame V.val a b) := by
  classical
  by_cases he : b.1 = a.1
  · by_cases ha : S.active a.1
    · simpa [frame,he,ha] using
        Chain.Polynomial.entry a.2 b.2
    · simp [frame,he,ha]
      exact Chain.Polynomial.const _
  · simp only [frame, Matrix.of_apply,Ne.symm he,ite_false]
    exact Chain.Polynomial.const _

theorem polynomial (o : Release k × Y) (x : X) :
    Chain.Polynomial (k := k) (fun V => S.eval V o x) := by
  simp only [eval, Matrix.of_apply]
  apply Chain.Polynomial.sum
  intro a
  apply Chain.Polynomial.sum
  intro b
  exact ((Chain.Polynomial.const _).mul (S.frame_poly a b)).mul (Chain.Polynomial.const _)

@[simp] theorem frame_one : S.frame 1 = 1 := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [frame,Matrix.one_apply,ite_and]

@[simp] theorem frame_adjoint (U : CMatrix (Data k)) :
    (S.frame U)ᴴ = S.frame Uᴴ := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    by_cases ha : S.active a <;> simp [frame, ha,Matrix.one_apply, eq_comm]
  · simp [frame,h,Ne.symm h]

theorem frame_mul (U V : CMatrix (Data k)) :
    S.frame U * S.frame V = S.frame (U*V) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : a = b
  · subst b
    by_cases ha : S.active a <;>
      simp [frame,ha,ite_mul,Finset.sum_ite_irrel,Matrix.one_apply,Matrix.mul_apply]
  · simp [frame,h,ite_mul,Finset.sum_ite_irrel]

theorem frame_iso (V : Basis k) : (S.frame V.val)ᴴ * S.frame V.val = 1 := by
  have hv : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  rw [frame_adjoint, frame_mul, hv,frame_one]

@[simp] theorem d_adjoint (i j : Data k) : (S.d i j)ᴴ = S.d j i := by
  classical
  ext ⟨a,u⟩ ⟨b,v⟩
  by_cases h : a = b
  · subst b
    simp [d,eq_comm,and_comm,and_assoc]
  · simp [d,h,Ne.symm h]

open scoped Classical in
theorem frame_d (V : CMatrix (Data k)) (i j : Data k) (a b : S.Wire) :
    (S.frame V * S.d i j) a b =
      if a.1 = b.1 ∧ S.active a.1 ∧ j = b.2 then V a.2 i else 0 := by
  classical
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      by_cases ha : S.active a <;> by_cases hv : j = v <;>
        simp [d,frame,ha,hv,mul_ite]
    · simp [d,h]
  · intro c _ h
    simp [frame,Ne.symm h]
  · simp

theorem frame_deriv (i j : Data k) (x y : S.Wire) :
    Haar.HasD i j (fun V => S.frame V.val x y)
      (fun V => (S.frame V.val * S.d i j) x y)
      (fun V => (S.frame V.val * S.d j i) x y) := by
  classical
  let : Nonempty (Data k) := ⟨i⟩
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  by_cases h : a = b
  · subst b
    by_cases ha : S.active a
    · simp only [frame_d,ha,true_and,eq_self]
      simpa only [frame,Matrix.of_apply,ha,ite_true,eq_self] using Haar.HasD.entry i j u v
    · simp only [frame_d]
      simp [frame,ha]
      exact Haar.HasD.const _ _ _
  · simp only [frame_d]
    simp [frame,h]
    exact Haar.HasD.const _ _ _

end Slot

namespace Chain
variable {k q : ℕ} (P : Chain k q)

structure Split where
  slot : (s : Fin q) → Slot k (P.X s.castSucc) (P.X s.succ)
  iso : ∀ s, (slot s).Isometric
  same : ∀ s V, P.step s V = (slot s).eval V

theorem Split.polynomial {P : Chain k q} (h : P.Split) : P.Holomorphic := by
  intro s y x
  simp only [h.same]
  exact (h.slot s).polynomial _ _

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
