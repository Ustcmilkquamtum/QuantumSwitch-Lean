import Accuracy.Allocation.Physical.Monotone

/-! # Count and fill remaining first-label calls -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped Kronecker

variable {T X Y : Register} {M N : ℕ}

def count (Ω : Finset (Slots M N)) := (Ω.filter (fun j => j.isLeft = true)).card

theorem count_call {Ω : Finset (Slots M N)} {i : Fin M} (hi : .inl i ∉ Ω) :
    count (insert (.inl i) Ω) = count Ω + 1 := by
  rw [count,Finset.filter_insert]
  rw [ite_eq_left (by simp), Finset.card_insert_of_notMem]
  · rfl
  · simp [hi]

theorem count_skip {Ω : Finset (Slots M N)} {i : Fin N} :
    count (insert (.inr i) Ω) = count Ω := by simp [count,Finset.filter_insert]

theorem count_all (M N : ℕ) : count (Finset.univ : Finset (Slots M N)) = M := by
  have h : ((Finset.univ : Finset (Slots M N)).filter (fun j => j.isLeft = true)) =
      Finset.univ.map (Function.Embedding.inl : Fin M ↪ Slots M N) := by
    ext x
    rcases x with i|i <;> simp
  rw [count,h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def passive (A : MatrixMap T T) : Slots M N → MatrixMap T T :=
  Sum.elim (fun _ => A) (fun _ => (Channel.idChannel T).map)

theorem passive_eq (t : Fin N) {Ω : Finset (Slots M N)} (ht : .inr t ∉ Ω)
    (d : Circuit (Circuit.homPorts (Slots M N) T) X Y Ω) (A B : MatrixMap T T) :
    d.run (onlyB (T := T) t A B) = d.run (passive (T := T) A) := by
  apply Circuit.run_congr
  rintro (i|i) hi
  · rfl
  · have ne : i ≠ t := by rintro rfl; exact ht hi
    simp [onlyB,passive,ne]

theorem passive_run (R : Register) (ρ : CMatrix (T × R)) :
    MatrixMap.kron (Channel.idChannel T).map (Channel.idChannel R).map ρ = ρ := by
  rw [show (Channel.idChannel T).map = MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix T))
    from rfl, Comb.kraus_memory (T := T)]
  simp [MatrixMap.ofKraus]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem active_run (C : Layout I T) (p : ℝ) (R : Register) (Z : CMatrix (Pair I))
    (s t : ℝ) (ρ : CMatrix (T × R)) :
    MatrixMap.kron (MatrixMap.ofKraus (subKraus C p Z s t)) (Channel.idChannel R).map ρ =
      ((s:ℂ) • (idle C p ⊗ₖ (1 : CMatrix R))) * ρ *
        ((s:ℂ) • (idle C p ⊗ₖ (1 : CMatrix R)))ᴴ +
      ∑ a : Letter I, (((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R)) * ρ *
        (((t:ℂ) • erased C p Z a) ⊗ₖ (1 : CMatrix R))ᴴ := by
  rw [Comb.kraus_memory (T := T)]
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,subKraus,
    Matrix.smul_kronecker]

end QuantumSwitch.Accuracy.Allocation.Physical
