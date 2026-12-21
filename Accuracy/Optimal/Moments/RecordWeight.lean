import Accuracy.Optimal.Moments.Energy

/-!
# Exponential estimates on selected records

The condition on the single-site Gram matrix admits arbitrary mixed
blocks. Only its two diagonal compressions have to be small.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexOrder MatrixOrder

variable {k q : ℕ}

namespace Axes

variable (u : Axes k)

theorem place_mono {A B : CMatrix (Data k)} (h : A ≤ B) :
    u.place A ≤ u.place B := by
  simpa only [Matrix.conjTranspose_conjTranspose,place] using
    sandwich_mono h u.embedᴴ

theorem represent_mono {A B : CMatrix (Data k)} (h : A ≤ B) :
    u.represent A ≤ u.represent B :=
  add_le_add_right (u.place_mono h) _

theorem represent_pos {A : CMatrix (Data k)} (h : A.PosSemidef) :
    (u.represent A).PosSemidef := by
  have he : (1-u.select)ᴴ * (1-u.select) = 1-u.select := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,select_adjoint,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,Matrix.mul_one,select_sq,
      sub_self, sub_zero]
  have hc : (1-u.select).PosSemidef :=
    he ▸ Matrix.posSemidef_conjTranspose_mul_self _
  exact hc.add (h.mul_mul_conjTranspose_same _)

def act (n : ℕ) (X : Type) [DecidableEq X] (g : CMatrix (Data k)) :
    CMatrix (Tape k n × X) :=
  power n (u.represent g) ⊗ₖ (1 : CMatrix X)

theorem act_mul (n : ℕ) (X : Type) [Fintype X] [DecidableEq X]
    (g f : CMatrix (Data k)) :
    u.act n X g * u.act n X f = u.act n X (g*f) := by
  rw [act,act,act, ← Matrix.mul_kronecker_mul,power_mul,u.represent_mul,Matrix.one_mul]

@[simp] theorem act_one (n : ℕ) (X : Type) [DecidableEq X] :
    u.act n X 1 = 1 := by
  rw [act,represent_one,power_one,Matrix.one_kronecker_one]

theorem act_adjoint (n : ℕ) (X : Type) [DecidableEq X]
    (g : CMatrix (Data k)) :
    (u.act n X g)ᴴ = u.act n X gᴴ := by
  rw [act,act,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    power_adjoint,represent_adjoint]

end Axes

namespace Chain

variable {P : Chain k q} {A η : ℝ}

theorem Controlled.exponential (h : P.Controlled A)
    (u : Axes k) (V : Basis k) (hη : 0 < η) (he : η ≤ 1/A)
    (t : Fin (q+1)) (g : CMatrix (Data k)) {B : CMatrix (Data k)}
    (hb : ∀ i j : Data k, i.1 = j.1 → B i j = 0)
    (hg : gᴴ * g ≤ 1 + η • (1 : CMatrix (Data k)) + B) :
    weight (u.act t.val (P.X t) g *ᵥ P.state V t) ≤
      Real.exp (A*k*load q k*η) := by
  obtain ⟨H⟩ := h u V η hη he
  rw [← energy_one,energy_pull,Matrix.mul_one,u.act_adjoint,u.act_mul]
  exact H.energy_le (u.represent_pos (Matrix.posSemidef_conjTranspose_mul_self _))
    hb (u.represent_mono hg) t

theorem Controlled.count (h : P.Controlled A)
    (u : Axes k) (V : Basis k) (hη : 0 < η) (he : η ≤ 1/A)
    (t : Fin (q+1)) :
    energy (power t.val (1 + η • u.select) ⊗ₖ (1 : CMatrix (P.X t))) (P.state V t) ≤
      Real.exp (A*k*load q k*η) := by
  obtain ⟨H⟩ := h u V η hη he
  have hu : u.select.PosSemidef := by
    rw [u.select_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  refine H.energy_le (Matrix.PosSemidef.one.add (hu.smul hη.le))
    (B := 0) (fun _ _ _ => rfl) ?_ t
  rw [add_zero,u.represent_tilt]

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
