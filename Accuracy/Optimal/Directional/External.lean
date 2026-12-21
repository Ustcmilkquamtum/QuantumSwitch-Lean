import Accuracy.Optimal.Directional.Complete

/-! # Invariance under a change in the outside register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

variable {X Y : Register}
    {f : Tape k n × X → ℂ} {g : Tape k n × Y → ℂ}
    {L C₁ C₂ C₅ θ b : ℝ}

/-- Equality of all quadratic forms on the released tests. -/
def SameTape {X Y : Register} (f : Tape k n × X → ℂ) (g : Tape k n × Y → ℂ) : Prop :=
  ∀ A : CMatrix (Tape k n),
    energy (A ⊗ₖ (1 : CMatrix X)) f = energy (A ⊗ₖ (1 : CMatrix Y)) g

theorem SameTape.isometry (f : Tape k n × X → ℂ) (W : Matrix Y X ℂ) (hW : Wᴴ * W = 1) :
    SameTape f (((1 : CMatrix (Tape k n)) ⊗ₖ W) *ᵥ f) := by
  intro A
  rw [energy_pull,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_one,hW]

theorem SameTape.symm (h : SameTape f g) : SameTape g f := fun A => (h A).symm

theorem SameTape.weight_eq (h : SameTape f g) : weight f = weight g := by
  simpa only [Matrix.one_kronecker_one,energy_one] using h 1

theorem SameTape.price (h : SameTape f g) (P : CMatrix (Tape k n)) :
    Signed.price (Double.density f) P = Signed.price (Double.density g) P := by
  rw [Signed.price,Signed.price,Double.density_test,Double.density_test,h]

theorem SameTape.uniform (h : SameTape f g) {e d : Bit} (u : Uniform f e d L C₁) :
    Uniform g e d L C₁ := by
  obtain ⟨M,N,hm,hn,db,dc,m,n,s⟩ := u
  exact ⟨M,N,hm,hn,db,dc,(h.price _).symm.le.trans m,(h.price _).symm.le.trans n,
    (h.price _).symm.le.trans s⟩

theorem SameTape.law (h : SameTape f g) (u : Axes k) : density f u = density g u :=
  funext fun x => h (symbol u n x)

theorem SameTape.transform (h : SameTape f g) (u : Axes k) (H : CMatrix (Data k)) :
    Directional.transform f u H = Directional.transform g u H := by
  funext x
  rw [Directional.transform,Directional.transform,h.law]

theorem SameTape.conclusions [NeZero k] (h : SameTape f g) (u : Conclusions f L C₁ C₂ C₅ θ b) :
    Conclusions g L C₁ C₂ C₅ θ b := by
  have hu (c d : Bit) (hcd : c ≠ d) := h.uniform (u.operator c d hcd)
  refine ⟨h.weight_eq.symm.trans u.normalized,?_,?_,?_,hu,?_,?_⟩
  · intro d x y hx hy
    have he (s : Finset (Fin n)) : Count.probability (jointSite d x y) g s =
        Count.probability (jointSite d x y) f s := by
      rw [Count.probability_eq (joint_projection d hx hy),
        Count.probability_eq (joint_projection d hx hy)]
      exact (h _).symm
    simp_rw [he]
    exact u.joint d x y hx hy
  · intro a
    rw [← h.law]
    exact u.mass a
  · intro a v e d hed t ht H
    rw [← h.transform]
    exact u.laplace a v e d hed t ht
  · intro c d hcd Ω _ μ V J hj hi ht x v mx mv hx hv
    obtain ⟨bi,bh⟩ := (hu c d hcd).bell J hi ht v hv (hj.bell g d mv)
    exact ⟨bi,bh,(hu c d hcd).signed J hi ht x v hx hv (hj.signed g c d mx mv)⟩
  · intro c d hcd Ω _ μ V J hj hi ht x v mx mv hx hv
    exact (hu c d hcd).basis J hi ht x v hx hv (fun a => hj.signed g c d (mx a) (mv a))

end QuantumSwitch.Accuracy.Optimal.Directional
