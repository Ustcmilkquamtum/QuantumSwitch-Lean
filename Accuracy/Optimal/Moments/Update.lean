import Accuracy.Optimal.Moments.Correction

/-! # One weighted addition to a prepared prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

/-- The four costs concern all increments, the local Bell term, one
exposed end of the array, and the pullback to the input respectively. -/
structure Update (A : Alphabet H) (L : Matrix Y X ℂ) (Q : CMatrix Y)
    (J K F : Op H Y Y) (a b t c : ℝ) : Prop where
  pre : Lᴴ * L = 1
  proj : Qᴴ = Q
  comm : Commute (spect H Q) J
  sK : Supported (spect H Q) K
  sF : Supported (spect H Q) F
  symm : Jᴴ = J
  all_symm : (J+(K+F))ᴴ = J+(K+F)
  j : Product A 1 a J
  f : Product A 1 b F
  all : Product A 1 a (J+(K+F))
  hit : Product A 1 t (J * spect H L)
  pull : Product A 1 c ((spect H L)ᴴ * J * spect H L)
  cancel : (spect H L)ᴴ * K * spect H L = 0

def outerCharge (n : ℕ) (D t c : ℝ) := n*(4*D*c) + (n*(4*D*t))^2

variable {A : Alphabet H} {P : CMatrix H} {D W Z' δ : ℝ} {v : X × H → ℂ}
  {L : Matrix Y X ℂ} {Q : CMatrix Y} {J K F : Op H Y Y}

namespace Update
variable (h : Update A L Q J K F a b t c)

include h in
theorem cancel_selected (P : CMatrix H) (v : X × H → ℂ) (m : ℕ) :
    energy (linearPart (liftOp Y P) K m) (spect H Q *ᵥ spect H L *ᵥ v) = 0 := by
  have hp : (spect H Q)ᴴ = spect H Q := by rw [spect_adj,h.proj]
  rw [energy_pull,move_linear,Supported.project h.sK hp,energy_pull,move_linear,h.cancel,linear_zero]
  simp [energy,overlap]

include h in
theorem step (hv : Prepared A P v k m D W)
    (hq : Prepared A P (spect H Q *ᵥ spect H L *ᵥ v) k m D Z')
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) (hn' : n ≤ m+m) :
    let B := liftOp Y P + (J+(K+F))
    let w := spect H L *ᵥ v
    let q := spect H Q *ᵥ w
    energy (B^n) w - δ*energy (B^n) q ≤
      energy (liftOp X P ^n) v + outerCharge n D t c * W^2 +
      (-δ*energy (liftOp Y P ^n) q + charge n D a b δ*Z'^2) := by
  dsimp only
  have hh := hv.boundary h.pre h.j h.symm h.hit h.pull hs hn hn'
  have he := hq.counter h.j h.f h.all h.symm h.all_symm (h.cancel_selected _ _ _) hd hd' hs hn hn'
  have hg := selected_pow (h.sK.add h.sF) (by rw [spect_adj,h.proj])
    ((show Commute (spect H Q) (liftOp Y P) from spect_move Q P).add_right h.comm)
    (spect H L *ᵥ v) n
  rw [add_assoc (liftOp Y P)] at hg
  unfold outerCharge
  linarith only [hh,he,hg]

end Update

end QuantumSwitch.Accuracy.Optimal.Moments
