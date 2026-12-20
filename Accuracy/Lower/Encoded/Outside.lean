import Accuracy.Lower.Encoded.Control

/-!
# Ordinary ordered calls on the complementary membership outcome
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open QuantumSwitch.Code (compress encode outside)

variable {T : Register} {n : ℕ}

def order (A B : Channel T T) (c : Bit) :=
  if c = 0 then B.comp A else A.comp B

abbrev Layer (T : Register) (n : ℕ) :=
  Circuit (Circuit.homPorts (Names n) T) T T.controlled Finset.univ

def linked (n : ℕ) (A B : Channel T T) : Circuit.Filling (Circuit.homPorts (Names n) T) :=
  fun i => (Sum.elim (fun _ => A) (fun _ => B) i).map

theorem outside_order (T : Register) (n : ℕ) (τ : State T) (c : Bit) :
    ∃ d : Layer T n, ∀ (A B : Channel T T) (X : CMatrix T),
      d.run (linked (T := T) n A B) X =
        (encode (put c)).map ((order (T := T) A B c).map X) := by
  by_cases h : c = 0
  · obtain ⟨d,hd⟩ := ordered_calls (T := T) τ (firstCall n) (secondCall n)
      (by simp [firstCall,secondCall])
    refine ⟨d.post (Z := T.controlled) (encode (put c)),?_⟩
    intro A B X
    rw [Circuit.run_post,LinearMap.comp_apply,order,ite_eq_left h]
    exact congrArg ((encode (put c)).map)
      (hd (Sum.elim (fun _ => A) (fun _ => B)) X)
  · obtain ⟨d,hd⟩ := ordered_calls (T := T) τ (secondCall n) (firstCall n)
      (by simp [firstCall,secondCall])
    refine ⟨d.post (Z := T.controlled) (encode (put c)),?_⟩
    intro A B X
    rw [Circuit.run_post,LinearMap.comp_apply,order,ite_eq_right h]
    exact congrArg ((encode (put c)).map)
      (hd (Sum.elim (fun _ => A) (fun _ => B)) X)

theorem put_sum {U : Type} [Fintype U] [DecidableEq U] (X : Bit → CMatrix U) (c d : Bit) :
    controlBlock (∑ b, (encode (put b)).map (X b)) c d =
      if c = d then X c else 0 := by
  have hs : controlBlock (∑ b, (encode (put b)).map (X b)) c d =
      ∑ b, controlBlock ((encode (put b)).map (X b)) c d := by
    ext i j
    simp only [controlBlock_apply,Matrix.sum_apply]
  rw [hs,Finset.sum_eq_single c]
  · rw [encode_put]
    simp [eq_comm]
  · intro b _ hb
    rw [encode_put]
    simp [hb.symm]
  · simp

def complementary {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (V : ReferenceIsometry a b) (A B : Channel b b) (X : CMatrix (Bit × b)) :=
  ∑ c : Bit, (encode (put c)).map
    ((order (T := .of b) A B c).map (outside V (controlBlock X c c)))

theorem reset_split {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (V : ReferenceIsometry a b) (σ : State a) (A B : Channel a a) (X : CMatrix (Bit × b)) :
    (qSwitch (reset V σ A) (reset V σ B)).map X =
      ((Channel.idChannel Bit).prod (encode V)).map
        ((qSwitch A B).map (compress (controlledIso V) X)) +
        complementary V (reset V σ A) (reset V σ B) X := by
  apply QuantumSwitch.Code.control_ext
  intro c d
  have hadd (M N : CMatrix (Bit × b)) :
      controlBlock (M+N) c d = controlBlock M c d + controlBlock N c d := rfl
  rw [hadd,QuantumSwitch.Code.on_target,complementary,put_sum]
  exact reset_switch V σ A B X c d

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
