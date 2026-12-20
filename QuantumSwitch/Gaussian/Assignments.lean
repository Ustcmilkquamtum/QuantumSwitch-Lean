import QuantumSwitch.Gaussian.Cycles

/-! # Summing Kronecker deltas by quotienting the index set into cycles -/

open Equiv Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {A I : Type} [Fintype A]

abbrev Colorings (σ : Perm A) (I : Type) := {a : A → I // ∀ i, a i = a (σ i)}

theorem constant_on_orbits (σ : Perm A) (a : Colorings σ I) {i j : A}
    (h : σ.SameCycle i j) : a.val i = a.val j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (a.property _)

def orbitEquiv (σ : Perm A) (I : Type) : Colorings σ I ≃ (Orbits σ → I) where
  toFun a := Quotient.lift a.val (fun _ _ h => constant_on_orbits σ a h)
  invFun g := ⟨fun i => g (orbitClass σ i),fun i => congrArg g (same_orbit σ i)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quotient.inductionOn q (fun _ => rfl)

variable [DecidableEq I]

theorem weight_ite (a b : A → I) (σ : Perm A) :
    matchWeight a b σ = if ∀ i, a i = b (σ i) then 1 else 0 := by
  simp [matchWeight,delta,Finset.prod_boole]

theorem weight_unique (a b : A → I) (σ : Perm A) :
    matchWeight a b σ = if b = (fun i => a (σ⁻¹ i)) then 1 else 0 := by
  rw [weight_ite]
  have h : (∀ i, a i = b (σ i)) ↔ b = (fun i => a (σ⁻¹ i)) := by
    constructor
    · intro he
      exact funext fun i => by simpa using (he (σ⁻¹ i)).symm
    rintro rfl i
    simp
  simp only [h]

variable [DecidableEq A]

theorem colors (I : Type) [Fintype I] [DecidableEq I] (σ : Perm A) :
    (∑ a : A → I, matchWeight a a σ) = (Fintype.card I : ℂ)^cycles σ := by
  classical
  let := Fintype.ofFinite (Orbits σ)
  have h := Fintype.card_congr (orbitEquiv σ I)
  rw [Fintype.card_fun] at h
  change Fintype.card {a : A → I // ∀ i, a i = a (σ i)} = _ at h
  rw [Fintype.card_subtype] at h
  simp_rw [weight_ite]
  rw [cycles,Nat.card_eq_fintype_card,← Nat.cast_pow,← h]
  simp

theorem intermediate_colors (I : Type) [Fintype I] [DecidableEq I] (σ τ : Perm A) :
    (∑ a : A → I, ∑ b, matchWeight a b σ * matchWeight a b τ) =
      (Fintype.card I : ℂ)^cycles (σ⁻¹ * τ) := by
  rw [← colors]
  refine sum_congr rfl fun a _ => ?_
  simp only [weight_unique _ _ σ,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    mem_univ,ite_true]
  rfl

theorem single_colors (I : Type) [Fintype I] [DecidableEq I] (σ : Perm A) :
    (∑ a : A → I, ∑ b, matchWeight a b σ) = (Fintype.card I : ℂ)^Fintype.card A := by
  simp [weight_unique]

end QuantumSwitch.Gaussian
