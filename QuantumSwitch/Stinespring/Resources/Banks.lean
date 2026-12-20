import QuantumSwitch.Stinespring.Resources.Flags

/-!
# Splitting a flagged word into two program banks

The first L sites and last L sites are relabeled using the recursive
tensor power convention. The result holds also for L = 0.
-/

namespace QuantumSwitch.Resource

open QIT Matrix

noncomputable section

def halves (L : ℕ) : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
  finSumFinEquiv.trans (finCongr (two_mul L).symm)

def split (D : Type) (L : ℕ) :
    Words (2 * L) D ≃ (TensorPower D L × TensorPower D L) :=
  ((Equiv.arrowCongr (halves L).symm (Equiv.refl D)).trans
    (Equiv.sumArrowEquivProdArrow (Fin L) (Fin L) D)).trans
      (Equiv.prodCongr (tensorPowerEquiv L).symm (tensorPowerEquiv L).symm)

def banks (Z : Type) (L : ℕ) : (Flags (2 * L) × Words (2 * L) Z) ≃
    (TensorPower (Fin 2 × Z) L × TensorPower (Fin 2 × Z) L) :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin 2) (fun _ => Z)).symm.trans
    (split (Fin 2 × Z) L)

variable {D Z : Type} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] {L : ℕ}

theorem split_entry (σ : State D) (u v : Words (2 * L) D) :
    ((σ.tensorPower L).prod (σ.tensorPower L)).matrix (split D L u) (split D L v) =
      ∏ i, σ.matrix (u i) (v i) := by
  change (Words.productState σ L).matrix
    (fun i => u (halves L (Sum.inl i))) (fun i => v (halves L (Sum.inl i))) *
    (Words.productState σ L).matrix
    (fun i => u (halves L (Sum.inr i))) (fun i => v (halves L (Sum.inr i))) = _
  rw [Words.productState_entry, Words.productState_entry,
    ← Equiv.prod_comp (halves L) (fun i => σ.matrix (u i) (v i)), Fintype.prod_sum_type]

theorem banks_entry (σ : State (Fin 2 × Z)) (x y : Flags (2 * L)) (u v : Words (2 * L) Z) :
    ((σ.tensorPower L).prod (σ.tensorPower L)).matrix (banks Z L (x,u)) (banks Z L (y,v)) =
      ∏ i, σ.matrix (x i,u i) (y i,v i) :=
  split_entry σ (fun i => (x i,u i)) (fun i => (y i,v i))

end

end QuantumSwitch.Resource
