import Accuracy.Lower.Encoded.Tree

/-! # The two taps used on the live input -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

variable {P : Probability} {k : ℕ}

def splitView (k : ℕ) : View k ≃ Address × Fin k := (Equiv.prodAssoc Bit Label (Fin k)).symm

def shiftAddress (J : Mask) : Address ≃ Address where
  toFun x := (x.1,flips J x.2)
  invFun x := (x.1,flips J x.2)
  left_inv := by
    rintro ⟨b,S,u,v⟩
    rcases J with ⟨a,c⟩
    cases u <;> cases v <;> cases a <;> cases c <;> rfl
  right_inv := by
    rintro ⟨b,S,u,v⟩
    rcases J with ⟨a,c⟩
    cases u <;> cases v <;> cases a <;> cases c <;> rfl

def tapA (P : Probability) (k : ℕ) : Tap P k (View k) Address where
  split := splitView k
  flip := shiftAddress onlyA
  amount x := shareA P x.2.1
  valid x := shareA_range P x.2.1

def tapB (P : Probability) (h : P.p ≤ 1/4) (k : ℕ) : Tap P k (View k) Address where
  split := splitView k
  flip := shiftAddress onlyB
  amount x := strengthB P x.2.1
  valid x := strengthB_range h x.2.1

def attenuate (u : Mask → ℝ) : CMatrix (View k) :=
  diagonal fun x => (u x.2.1.1 : ℂ)

theorem step_off (T : Tap P k (View k) Address) (f : Mask → ℝ)
    (hs : T.split = splitView k) (hf : ∀ x, T.amount x = f x.2.1) :
    T.step false 1 = attenuate (fun S => attenuation (f S)) := by
  ext ⟨b,y,j⟩ ⟨c,x,i⟩
  by_cases hb : b = c <;> by_cases hy : y = x <;> by_cases hj : j = i <;>
    simp [Tap.step,Tap.origin,Tap.route,hs,hf,splitView,amplitude,attenuate,
      Matrix.one_apply,hb,hy,hj]

theorem step_on (T : Tap P k (View k) Address) (f : Mask → ℝ) (J : Mask)
    (hs : T.split = splitView k) (hf : ∀ x, T.amount x = f x.2.1) (hj : T.flip = shiftAddress J)
    (M : CMatrix (Fin k)) :
    T.step true M =
      dress J (fun S => Real.sqrt (f S)) (switchOp M (1 : CMatrix (Fin k))) := by
  ext ⟨b,y,j⟩ ⟨c,x,i⟩
  have he : (T.origin true (b,y,j)).1 = (T.split (c,x,i)).1 ↔
      b = c ∧ y = flips J x := by
    change T.flip.symm (T.split (b,y,j)).1 = _ ↔ _
    rw [hj,Equiv.symm_apply_eq,hs]
    change (b,y) = (c,flips J x) ↔ _
    simp only [Prod.mk.injEq]
  rw [Tap.step,Matrix.of_apply,if_congr he rfl rfl,dress_apply,switchOp_apply]
  simp only [Tap.origin,Equiv.trans_apply,Equiv.prodCongr_apply,
    hs,hf,amplitude,ite_true,Matrix.one_mul,Matrix.mul_one,ite_self]
  by_cases hb : b = c <;> by_cases hy : y = flips J x <;> simp [hb,hy,splitView]

theorem stepA (P : Probability) (M : CMatrix (Fin k)) :
    (tapA P k).step true M =
      dress onlyA (coefficient P onlyA) (switchOp M 1) := by
  rw [step_on _ (shareA P) onlyA rfl (fun _ => rfl) rfl]
  simp_rw [amplitudeA]

theorem stepB (h : P.p ≤ 1/4) (M : CMatrix (Fin k)) :
    (tapB P h k).step true M * (tapA P k).step false 1 =
      dress onlyB (coefficient P onlyB) (switchOp 1 M) := by
  rw [step_on _ (strengthB P) onlyB rfl (fun _ => rfl) rfl,
    step_off _ (shareA P) rfl (fun _ => rfl)]
  ext ⟨b,y,j⟩ ⟨c,x,i⟩
  rw [attenuate,Matrix.mul_diagonal,dress_apply,dress_apply,switchOp_apply,switchOp_apply]
  simp only [Matrix.one_mul,Matrix.mul_one,ite_self]
  by_cases hy : y = flips onlyB x
  · simp only [hy,ite_true]
    rw [mul_right_comm,← Complex.ofReal_mul,amplitudeB h]
  · simp [hy]

theorem step_none (h : P.p ≤ 1/4) :
    (tapB P h k).step false 1 * (tapA P k).step false 1 =
      attenuate (residue P) := by
  rw [step_off _ (strengthB P) rfl (fun _ => rfl),step_off _ (shareA P) rfl (fun _ => rfl)]
  simp only [attenuate,Matrix.diagonal_mul_diagonal,residue,Complex.ofReal_mul,mul_comm]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
